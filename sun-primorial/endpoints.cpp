// Exact prefix comparison for the counterexample reported by @Lede-dev.
// g++ -std=c++20 -O3 endpoints.cpp -o endpoints && ./endpoints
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
    u64 final = 1;
    u32 k=0;
    for (u32 i=0; i<=1601; ++i) {
        const u32 b = i == 0 ? 635 : 140923 + (i-1)*524288;
        while (k<n && primes[k]<b) {
            final = final * primes[k] % n;
            ++k;
            if (k<n && final==37296024) return 4;
        }
        std::cout << b << ' ' << final << ' ' << k << '\n';
    }
    if (k!=n || final!=37296024 || primes.back()!=839001721) return 5;
    return 0;
}

