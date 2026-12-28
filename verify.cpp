// Check a single expanded frame. Usage: ./verify g n < frame-g-n.csv
// C++17 standard library only. The order of rows, and of points within
// a row, is immaterial. Class c omits group c/g. Group i has consecutive
// labels 2gi .. 2gi+2g-1, the first g of them marked.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstddef>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

using size_type = std::size_t;
static void check(bool valid, const char* message) {
    if (!valid) throw std::invalid_argument(message);
}
static size_type parse(std::string_view s) {
    size_type value = 0;
    const auto last = s.data() + s.size();
    auto result = std::from_chars(s.data(), last, value);
    check(result.ec == std::errc{} && result.ptr == last, "invalid unsigned integer");
    return value;
}
static size_type times(size_type a, size_type b) {
    check(!a || b <= std::numeric_limits<size_type>::max()/a, "size overflow");
    return a*b;
}
static std::array<size_type,4> read_row(std::string_view row) {
    std::array<size_type,4> result{};
    for (size_type j = 0; j < 3; ++j) {
        const auto sep = row.find(',');
        check(sep != std::string_view::npos, "short record");
        result[j] = parse(row.substr(0, sep));
        row.remove_prefix(sep+1);
    }
    result[3] = parse(row);
    return result;
}
int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    size_type line = 0;
    try {
        check(argc == 3, "usage: verify g n < input.csv");
        const auto g = parse(argv[1]), n = parse(argv[2]);
        check(g >= 1 && n >= 2, "nonpositive g or too few groups");
        const auto group_size = times(2,g);
        const auto v = times(n,group_size);
        const auto classes = v/2;
        const auto total = times(classes,v-group_size);
        std::vector<bool> attends(times(classes,v), false);
        std::vector<bool> edge(times(v,v), false);
        size_type blocks = 0, pairs = 0, inside_pairs = 0, inside_blocks = 0;
        std::string row;
        while (std::getline(std::cin,row)) {
            ++line;
            if (!row.empty() && row.back() == '\r') row.pop_back();
            if (line == 1) {
                check(row == "class,x,y,z", "wrong header");
                continue;
            }
            const auto t = read_row(row);
            const auto c = t[0];
            check(c < classes, "unknown class");
            size_type marked = 0;
            for (size_type i = 1; i <= 3; ++i) {
                auto x = t[i];
                check(x < v, "unknown point");
                check(c/g != x/group_size, "point in omitted group");
                check(!attends[c*v+x], "point repeated in class");
                attends[c*v+x] = true;
                const bool m = x % group_size < g;
                marked += m;
                for (size_type j = 1; j < i; ++j) {
                    auto y = t[j];
                    check(x/group_size != y/group_size, "intragroup pair");
                    const auto position = std::min(x,y)*v + std::max(x,y);
                    check(!edge[position], "repeated pair");
                    edge[position] = true;
                    ++pairs;
                    inside_pairs += (m && y % group_size < g);
                }
            }
            check(marked == 1 || marked == 3, "wrong marking");
            ++blocks;
            inside_blocks += (marked == 3);
        }
        check(line != 0 && std::cin.eof() && !std::cin.bad(), "input error");
        for (size_type x = 0; x < v; ++x) {
            for (size_type c = 0; c < classes; ++c)
                check(attends[c*v+x] == (x/group_size != c/g), "class coverage");
            for (size_type y = x+1; y < v; ++y)
                check(edge[x*v+y] == (x/group_size != y/group_size), "pair coverage");
        }
        check(pairs == total && 3*blocks == total, "wrong totals");
        check(4*inside_pairs == total && 3*inside_blocks == inside_pairs,
              "wrong marked totals");
        std::cout << "PASS " << g << ' ' << n << ' ' << blocks << ' ' << pairs
                  << ' ' << inside_pairs << '\n';
        return 0;
    } catch (const std::exception& e) {
        std::cerr << "FAIL at line " << line << " or after it: " << e.what() << '\n';
        return 1;
    }
}
