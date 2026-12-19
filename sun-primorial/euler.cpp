// Exact prefix comparison for the counterexample reported by @Lede-dev.
// g++ -std=c++20 -O3 euler.cpp -o euler && ./euler
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;

int main() {
    constexpr u32 n = 43046721, limit = 840000000;
    // Euler's sieve. Each composite is marked by its least prime divisor
    // times its complementary factor, once. Stop only after n primes.
    std::vector<bool> composite(limit + 1);
    std::vector<u32> primes;
    primes.reserve(n);
    for (u32 i = 2; i <= limit && primes.size() < n; ++i) {
        if (!composite[i]) primes.push_back(i);
        for (u32 p : primes) {
            const u64 x = u64(i) * p;
            if (x > limit) break;
            composite[x] = true;
            if (i % p == 0) break;
        }
    }
    if (primes.size() != n) throw std::runtime_error("sieve bound too small");
    std::array<u32, 33> demo{};
    demo[0] = 1;
    for (u32 i = 1; i <= 32; ++i) demo[i] = (demo[i-1] * primes[i-1]) % 32;
    if (demo[32] != demo[23] || (demo[32] + demo[8]) % 32) return 1;
    std::cout << "P_32, P_23, P_8 (mod 32)  " << demo[32] << ' '
              << demo[23] << ' ' << demo[8] << '\n';
    u64 final = 1;
    for (auto p : primes) final = (final * p) % n;
    std::cout << "n, p_n, P_n (mod n)  " << n << ' ' << primes.back()
              << ' ' << final << '\n';
    std::array<u32,17> agree{}, opposite{};
    u64 prev = 1;
    for (u32 k = 1; k < n; ++k) {
        prev = (prev * primes[k-1]) % n;
        auto record = [&](u64 diff, auto& bins, char sign) {
            u32 t = 0;
            while (t < 16 && diff % 3 == 0) {
                diff /= 3;
                ++t;
            }
            ++bins[t];
            if (t >= 15)
                std::cout << sign << "  " << k << ' ' << prev << ' ' << t << '\n';
        };
        record(n + prev - final, agree, '+');
        record(prev + final, opposite, '-');
    }
    if (prev * primes.back() % n != final) return 2;
    for (int j = 15; j >= 0; --j) {
        agree[j] += agree[j+1];
        opposite[j] += opposite[j+1];
    }
    std::cout << "power, #equal, #opposite (all earlier prefixes)\n";
    for (u32 j = 0; j <= 16; ++j)
        std::cout << j << ' ' << agree[j] << ' ' << opposite[j] << '\n';
    return agree[16] == 0 && opposite[16] != 0 ? 0 : 3;
}
