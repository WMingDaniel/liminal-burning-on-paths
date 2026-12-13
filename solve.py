"""Exact minimax for path liminal burning. Python 3.10+, no dependencies."""
from functools import cache
from itertools import combinations
import argparse

def solve(n, k, fresh=False):
    if min(n, k) < 1:
        raise ValueError("positive parameters required")
    mask = (1 << n) - 1
    def spread(b):
        return (b | (b << 1) | (b >> 1)) & mask
    @cache
    def play(b, r):
        # Start of round after propagation. r = revealed but unburned.
        if b == mask:
            return 0
        hidden = [1 << i for i in range(n) if not ((b | r) >> i & 1)]
        worst = 0
        for group in combinations(hidden, min(k, len(hidden))):
            new = sum(group)
            choices = new if fresh else r | new
            best = n + 1
            while True:
                x = choices & -choices
                fire = b | x
                after = spread(fire)
                # A final propagation requires a round even with no new source.
                value = 1 if fire == mask else 1 + max(1, play(after, (r | new) & ~after))
                best = min(best, value)
                choices ^= x
                if not choices or best <= worst:
                    break
            worst = max(worst, best)
        return worst
    result = play(0, 0)
    play.cache_clear()
    return result

def bound(n, k):
    return (n + k) // (k + 1) + k // 2

if __name__ == '__main__':
    p = argparse.ArgumentParser()
    p.add_argument('--limit', type=int, default=10)
    p.add_argument('--fresh', action='store_true')
    args = p.parse_args()
    print('n,k,value,bound,excess')
    for n in range(1, args.limit + 1):
        for k in range(1, n + 1):
            v = solve(n, k, args.fresh)
            print(n, k, v, bound(n,k), v-bound(n,k), sep=',', flush=True)
