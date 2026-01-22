/*
Description: 
This program solves the Fore & Aft using A* search. The board is represented as a 1D vector of characters 
with RED, BLUE, EMPTY, and START tokens. Each board state is stored in a hash table to avoid revisiting states. 
The A* search uses a heuristic based on the total distance of misplaced tokens from their goal positions 
(numberOfWrongTokens function). Moves and jumps are considered in four cardinal directions.

Data Structures Used: 
- Vector for board representation and board states
- Hash table for visited states
- Priority queue (min-heap) for frontier in A* search

Search Method and Heuristic:
- A* search with f(n) = g(n) + h(n)
  g(n) = cost to reach current state (number of moves)
  h(n) = heuristic based on misplaced tokens’ distances to goal

Performance Summary:
- Can solve 5x5, 7x7, and 9x9 boards quickly (<1s)
- 11x11 board is computationally intensive; A* search is necessary to find solution efficiently
- Tracks nodes expanded and solution depth; outputs solution path to a file
*/


#include <iostream>
#include <vector>
#include <string>
#include <cmath>
#include <queue>
#include <fstream>
#include <ctime>
#include <algorithm>
#include <iomanip>
#include <memory>

using namespace std;

// Using unsigned int for hash table indices
typedef unsigned int u_int32;

// Constants to represent different tokens on the board
#define RED   'R'
#define BLUE  'B'
#define EMPTY 'E'
#define START 'S'

// Enum for directions used in moves and jumps
enum CARDINAL_DIRECTIONS { NORTH = 0, EAST = 1, SOUTH = 2, WEST = 3 };

// Enum for entries in the hash table
enum EntryType { ACTIVE, EMPTY_ENTRY, DELETED };

// Options for board sizes in menu
enum SizeOptions { FIVE = 1, SEVEN = 2, NINE = 3, ELEV = 4, QUIT = 5 };

// Generic hash table class using double hashing
template <class T>
class Hash {
private:
    // Node structure for hash table
    struct HashNode {
        T element;
        EntryType info;
        HashNode() : element(T()), info(EMPTY_ENTRY) {}
        HashNode(const T& e, EntryType i) : element(e), info(i) {}
    };

    vector<HashNode> array; // underlying array
    u_int32 size;           // size of hash table
    u_int32 numberOfItems;  // current number of active items

    // Primary hash function using DJB2
    u_int32 hash(T value) const {
        u_int32 hashValue = 5381;
        for (size_t i = 0; i < value.length(); i++)
            hashValue = ((hashValue << 5) + hashValue) + value[i];
        return hashValue;
    }

    // Secondary hash function for double hashing
    u_int32 hash2(T value) const {
        u_int32 hashValue = 773;
        for (size_t i = 0; i < value.length(); i++)
            hashValue = ((hashValue << 3) + hashValue) + 1 + value[i];
        return hashValue;
    }

    // Rehash table when load factor exceeds threshold
    void rehash() {
        vector<HashNode> oldArray = array;
        size = (size * 2) + 1;
        array.assign(size, HashNode());
        numberOfItems = 0;
        for (size_t i = 0; i < oldArray.size(); i++) {
            if (oldArray[i].info == ACTIVE) Insert(oldArray[i].element);
        }
    }

    bool IsActive(u_int32 pos) const { return (array[pos].info == ACTIVE); }

    // Insert element into hash table
    bool Insert(const T& value) {
        if (size > 0 && (double)numberOfItems / (double)size > 0.6) rehash();
        u_int32 h1 = hash(value);
        u_int32 h2 = hash2(value);
        for (u_int32 i = 0; ; i++) {
            u_int32 pos = (h1 + i * h2) % size;
            if (array[pos].info != ACTIVE) {
                array[pos] = HashNode(value, ACTIVE);
                numberOfItems++;
                return true;
            } else if (array[pos].element == value) return false; // already exists
        }
    }

public:
    Hash(u_int32 size = 101) : size(size), numberOfItems(0) { array.resize(size); }
    
    // Clear hash table
    void clear() { fill(array.begin(), array.end(), HashNode()); numberOfItems = 0; }
    
    void insertEntry(T value) { Insert(value); }
    
    // Check if element exists
    bool isThere(T value) {
        if (numberOfItems == 0) return false;
        u_int32 h1 = hash(value), h2 = hash2(value);
        for (u_int32 i = 0; i <= size; i++) {
            u_int32 pos = (h1 + i * h2) % size;
            if (array[pos].info == EMPTY_ENTRY) return false;
            if (array[pos].info == ACTIVE && array[pos].element == value) return true;
        }
        return false;
    }
    
    // Simple equality check
    bool equalHash(T check, T goal) { return check == goal; }
};

// Global hash table to store visited board states
Hash<string> stateHash(20000003);

// Class representing a position on the board
class Position {
public:
    int row, col;
    u_int32 size_;
    Position() : row(0), col(0), size_(0) {}
    Position(int r, int c) : row(r), col(c), size_(0) {}
    
    void setPosition(int r, int c) { row = r; col = c; }
    void setBoardSize(u_int32 size) { size_ = size; }

    // Check if position is valid (inside playable area)
    bool valid() {
        int sized2 = size_ >> 1;
        if (row < 0 || col < 0 || row >= (int)size_ || col >= (int)size_) return false;
        if (row < sized2 && col > sized2) return false;
        if (row > sized2 && col < sized2) return false;
        return true;
    }

    // Return a new position offset from current
    Position movePositionTo(const Position& offset) const {
        Position newPos(*this);
        newPos.row += offset.row;
        newPos.col += offset.col;
        return newPos;
    }

    bool operator==(const Position& rhs) const { return (row == rhs.row && col == rhs.col); }
    Position& operator+=(const Position& pos) { row += pos.row; col += pos.col; return *this; }
};

// Predefined move and jump offsets
const Position MOVES[4] = { Position(0,-1), Position(1,0), Position(0,1), Position(-1,0) };
const Position JUMPS[4] = { Position(0,-2), Position(2,0), Position(0,2), Position(-2,0) };

// Class representing a board state
class Board {
public:
    Board* parent_;               // pointer to parent state
    Position emptySlotIndex;      // position of empty/start slot
    vector<char> board;           // 1D representation of board
    string chargrid;              // string version for hashing
    int fCost, gCost, hCost;      // costs for A* search
    u_int32 size_;

    // Initialize board with starting configuration
    Board(u_int32 size) : parent_(NULL), size_(size) {
        fCost = gCost = 999; hCost = 0;
        board.reserve(size * size);
        chargrid = "";
        u_int32 sized2 = size >> 1;

        // Fill board with RED/BLUE in opposite quadrants
        for (u_int32 i = 0; i < size; ++i) {
            for (u_int32 j = 0; j < size; j++) {
                char t = ((i <= sized2 && j <= sized2) ? RED : (i >= sized2 && j >= sized2) ? BLUE : EMPTY);
                board.push_back(t); chargrid += t;
            }
        }
        // Place the start/empty slot in the center
        board[(size * size) >> 1] = START; 
        chargrid[(size * size) >> 1] = START;
        emptySlotIndex.setPosition(sized2, sized2); emptySlotIndex.setBoardSize(size);
    }

    // Copy constructor
    Board(const Board& copy) {
        parent_ = copy.parent_; size_ = copy.size_; chargrid = copy.chargrid;
        board = copy.board; emptySlotIndex = copy.emptySlotIndex;
        fCost = copy.fCost; gCost = copy.gCost; hCost = copy.hCost;
    }

    Board& operator=(const Board& rhs) {
        if (this != &rhs) {
            parent_ = rhs.parent_; size_ = rhs.size_; chargrid = rhs.chargrid;
            board = rhs.board; emptySlotIndex = rhs.emptySlotIndex;
            fCost = rhs.fCost; gCost = rhs.gCost; hCost = rhs.hCost;
        }
        return *this;
    }

    // Swap two positions and return new board
    Board swapPositions(const Position& slot, const Position& token) const {
        Board newBoard(*this);
        std::swap(newBoard.board[size_ * slot.row + slot.col], newBoard.board[size_ * token.row + token.col]);
        std::swap(newBoard.chargrid[size_ * slot.row + slot.col], newBoard.chargrid[size_ * token.row + token.col]);
        if (newBoard.emptySlotIndex == slot) newBoard.emptySlotIndex = token;
        return newBoard;
    }

    // Reverse board (used for goal state)
    void reverse() { std::reverse(board.begin(), board.end()); std::reverse(chargrid.begin(), chargrid.end()); }

    // Heuristic: Manhattan distance to center
    void distance(const Position& pos) {
        int sized2 = size_ >> 1;
        hCost = abs((int)pos.row - sized2) + abs((int)pos.col - sized2);
    }

    // Heuristic: count total "wrong" tokens
    void numberOfWrongTokens() {
        int totalDist = 0; int sized2 = (int)(size_ >> 1);
        for (int i = 0; i < (int)size_; ++i) {
            for (int j = 0; j < (int)size_; ++j) {
                char token = board[size_ * i + j];
                if (token == RED && !(i >= sized2 && j >= sized2)) totalDist += abs(i - sized2) + abs(j - sized2);
                else if (token == BLUE && !(i <= sized2 && j <= sized2)) totalDist += abs(i - sized2) + abs(j - sized2);
            }
        }
        hCost = totalDist * 4; // scale factor
    }

    char tokenForPosition(const Position& pos) const { return board[size_ * pos.row + pos.col]; }

    // Check if a move to empty slot is valid
    bool validMove(const Position& offset, CARDINAL_DIRECTIONS dir) {
        Position newPos = emptySlotIndex.movePositionTo(offset);
        newPos.setBoardSize(size_);
        if (!newPos.valid()) return false;
        char t = tokenForPosition(newPos);
        return (dir == NORTH || dir == WEST) ? (t == RED) : (t == BLUE);
    }

    // Check if a jump move is valid
    bool validJump(const Position& offset, CARDINAL_DIRECTIONS dir) {
        Position newPos = emptySlotIndex.movePositionTo(offset);
        Position midPos = emptySlotIndex;
        newPos.setBoardSize(size_); midPos.setBoardSize(size_);
        if (!newPos.valid()) return false;
        if (dir == NORTH) { midPos += Position(0,-1); return (tokenForPosition(newPos) == RED && tokenForPosition(midPos) == BLUE); }
        if (dir == EAST)  { midPos += Position(1,0);  return (tokenForPosition(newPos) == BLUE && tokenForPosition(midPos) == RED); }
        if (dir == SOUTH) { midPos += Position(0,1);  return (tokenForPosition(newPos) == BLUE && tokenForPosition(midPos) == RED); }
        if (dir == WEST)  { midPos += Position(-1,0); return (tokenForPosition(newPos) == RED && tokenForPosition(midPos) == BLUE); }
        return false;
    }

    // Generate all valid successor states
    void possibleStates(vector<Board>& states) {
        states.clear();
        for (int i = 0; i < 4; i++) {
            if (validMove(MOVES[i], (CARDINAL_DIRECTIONS)i)) {
                Board temp = swapPositions(emptySlotIndex, emptySlotIndex.movePositionTo(MOVES[i]));
                if (!stateHash.isThere(temp.chargrid)) {
                    temp.parent_ = new Board(*this); temp.numberOfWrongTokens();
                    stateHash.insertEntry(temp.chargrid); states.push_back(temp);
                }
            }
            if (validJump(JUMPS[i], (CARDINAL_DIRECTIONS)i)) {
                Board temp = swapPositions(emptySlotIndex, emptySlotIndex.movePositionTo(JUMPS[i]));
                if (!stateHash.isThere(temp.chargrid)) {
                    temp.parent_ = new Board(*this); temp.numberOfWrongTokens();
                    stateHash.insertEntry(temp.chargrid); states.push_back(temp);
                }
            }
        }
    }

    // Comparison operator for hashing and output
    friend bool operator==(const Board& lhs, const Board& rhs) { return lhs.chargrid == rhs.chargrid; }
    friend ostream& operator<<(ostream& os, const Board& b) {
        for (u_int32 i = 0; i < b.size_; i++) {
            for (u_int32 j = 0; j < b.size_; j++) os << b.board[b.size_ * i + j] << " ";
            os << "\n";
        }
        return os;
    }
};

// Comparator for priority queue (min-heap based on fCost)
struct BoardComparator {
    bool operator()(const Board* lhs, const Board* rhs) const { return lhs->fCost > rhs->fCost; }
};

// Trace back the path from goal to start
void reconstructPath(Board* node, vector<Board*>& path) {
    while (node != NULL) { path.push_back(node); node = node->parent_; }
    reverse(path.begin(), path.end());
}

// Output solution to file
void printSolution(Board* goal, const string& filename, int nodes, double time) {
    vector<Board*> path; reconstructPath(goal, path);
    ofstream outfile(filename);
    outfile << "Board Size: " << goal->size_ << "x" << goal->size_ << "\nNodes Expanded: " << nodes 
            << "\nSolution Depth: " << (path.size() - 1) << "\nTime: " << time << "s\n\nSolution Path:\n";
    for (size_t i = 0; i < path.size(); i++) outfile << "Step " << i << ":\n" << *path[i] << "\n";
    outfile.close();
    cout << "Solution written to " << filename << endl;
}

// Main A* solver function
void solve(Board& start, Board& goal) {
    priority_queue<Board*, vector<Board*>, BoardComparator> frontier;
    Board* startNode = new Board(start);
    startNode->gCost = 0; startNode->numberOfWrongTokens(); startNode->fCost = startNode->hCost;
    frontier.push(startNode); stateHash.insertEntry(start.chargrid);
    
    int nodesExpanded = 0; clock_t startTime = clock();
    while (!frontier.empty()) {
        Board* current = frontier.top(); frontier.pop(); nodesExpanded++;
        if (*current == goal) {
            double elapsed = (double)(clock() - startTime) / CLOCKS_PER_SEC;
            cout << "Solution found! Nodes: " << nodesExpanded << endl;
            printSolution(current, "best" + to_string(current->size_) + ".out", nodesExpanded, elapsed);
            return;
        }
        vector<Board> successors; current->possibleStates(successors);
        for (auto& s : successors) {
            Board* sn = new Board(s); sn->gCost = current->gCost + 1;
            sn->fCost = sn->gCost + sn->hCost; frontier.push(sn);
        }
    }
    cout << "No solution found." << endl;
}

// Menu for selecting board size
int SizeMenu() {
    int choice;
    cout << "\n=== Select Board Size ===\n1. 5x5\n2. 7x7\n3. 9x9\n4. 11x11\n5. Quit\nEnter choice: ";
    cin >> choice;
    return (choice < 1 || choice > 5) ? SizeMenu() : choice;
}

int main() {
    int choice;
    while ((choice = SizeMenu()) != QUIT) {
        int sizes[] = {0, 5, 7, 9, 11};
        int size = sizes[choice];
        Board start(size), goal(size); goal.reverse(); 
        stateHash.clear(); // clearing visited states
        solve(start, goal); // running A* search
    }
    return 0;
}
