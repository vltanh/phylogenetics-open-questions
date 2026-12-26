// Exhaustive subset dynamic program for complete tables, with leaf 0 as outgroup.
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;

int optimum(int n, const string& digits) {
    const int limit = 1 << n;
    const int size = limit >> 1;
    vector<vector<int>> edges(n*n, vector<int>(size));
    vector<vector<int>> degree(n, vector<int>(size));
    int index = 0;
    auto record = [&](int a, int b, int c, int d) {
        if (a == 0 || b == 0) return;
        const int x = (1 << (a-1)) | (1 << (b-1));
        degree[c][x]++;
        degree[d][x]++;
        if (d) degree[c][x | (1 << (d-1))]--;
        if (c) degree[d][x | (1 << (c-1))]--;
        if (c && d)
            edges[min(c,d)*n + max(c,d)][x]++;
    };
    for (int a = 0; a < n; ++a)
        for (int b = a+1; b < n; ++b)
            for (int c = b+1; c < n; ++c)
                for (int d = c+1; d < n; ++d) {
                    array<int,3> rest = {b,c,d};
                    int k = digits.at(index++) - '0';
                    if (k < 0 || k > 2) throw invalid_argument("resolution");
                    int x = rest[k], y = rest[(k+1)%3], z = rest[(k+2)%3];
                    record(a,x,y,z);
                    record(y,z,a,x);
                }
    if (index != int(digits.size())) throw invalid_argument("table size");
    auto accumulate_subsets = [size](vector<vector<int>>& rows) {
        for (auto& v : rows)
            for (int p = 1; p < size; p *= 2)
                for (int s = 0; s < size; ++s)
                    if (s & p) v[s] += v[s ^ p];
    };
    accumulate_subsets(degree);
    accumulate_subsets(edges);
    vector<int> best(size,0);
    auto leaf = [](unsigned bits) { return countr_zero(bits)+1; };
    for (int s = 1; s < size; ++s) {
        int first = s & -s;
        for (int mask = s ^ first; mask; mask = (mask-1) & (s ^ first)) {
            int a = s ^ mask, b = mask;
            int value = best[a] + best[b];
            for (int x = a; x; x &= x-1)
                value += degree[leaf(x)][b];
            for (int y = b; y; y &= y-1)
                value += degree[leaf(y)][a];
            if (popcount(unsigned(a)) > popcount(unsigned(b))) swap(a, b);
            for (int x = a; x; x &= x-1)
                for (int y = x & (x-1); y; y &= y-1)
                    value -= 3 * edges[leaf(x)*n + leaf(y)][b];
            best[s] = max(best[s],value);
        }
    }
    return index - best.back();
}

int main() {
    int n;
    string digits;
    while (cin >> n >> digits) {
        if (n < 4 || n > 15) throw invalid_argument("size");
        cout << optimum(n, digits) << endl;
    }
}
