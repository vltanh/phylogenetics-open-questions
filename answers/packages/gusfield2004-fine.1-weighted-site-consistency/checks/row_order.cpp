// Build against the external pc-tree library. See README.md for the pinned source.
#include <pctree/PCTree.h>
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>

int main() {
    using pc_tree::PCNode;
    using pc_tree::PCTree;
    int rows, cols;
    if (!(std::cin >> rows >> cols) || rows < 2 || cols < 0) return 1;
    std::vector<PCNode*> leaves;
    PCTree tree(rows + 1, &leaves);
    for (int j = 0; j < cols; ++j) {
        std::string column;
        if (!(std::cin >> column) || column.size() != static_cast<size_t>(rows)) return 1;
        std::vector<PCNode*> support;
        for (int i = 0; i < rows; ++i) {
            if (column[i] == '1') support.push_back(leaves[i]);
            else if (column[i] != '0') return 1;
        }
        if (support.size() > 1 && !tree.makeConsecutive(support)) return 2;
    }

    // The final leaf belongs to no restriction. Start just after it on the circle.
    auto order = tree.currentLeafOrder();
    auto pivot = std::find(order.begin(), order.end(), leaves[rows]);
    if (pivot == order.end()) return 1;
    std::rotate(order.begin(), pivot + 1, order.end());
    std::vector<int> row_by_id;
    for (int i = 0; i < rows; ++i) {
        auto id = static_cast<size_t>(leaves[i]->index());
        if (row_by_id.size() <= id) row_by_id.resize(id + 1);
        row_by_id[id] = i;
    }
    for (auto* leaf : order) {
        if (leaf != leaves[rows]) std::cout << row_by_id[leaf->index()] << ' ';
    }
    std::cout << '\n';
}
