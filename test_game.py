"""Independent set-based game tree, without pruning, and regression tests."""
from functools import cache
from itertools import combinations
from pathlib import Path
import csv
import unittest
from solve import solve, bound


def reference(n, k, fresh=False):
    path = frozenset(range(1, n + 1))

    @cache
    def value(unburned, old):
        # This round starts with spread. Even a final spread costs a round.
        fire = path - unburned
        live = frozenset(v for v in unburned if not ({v-1, v+1} & fire))
        if not live:
            return 1
        hidden = live - old
        delays = []
        for group in combinations(hidden, min(k, len(hidden))):
            shown = (old & live).union(group)
            options = set(group) if fresh else shown
            if not options:
                delays.append(1 + value(live, shown))
            else:
                delays.append(min(1 if len(live) == 1 else
                                  1 + value(live - {x}, shown - {x}) for x in options))
        return max(delays)

    answer = value(path, frozenset())
    value.cache_clear()
    return answer


def exact_two(n):
    return 1 + (n+1)//3 + int(n in (4, 7))


class Checks(unittest.TestCase):
    def test_independent(self):
        for fresh in (False, True):
            for n in range(1, 11):
                for k in range(1, n+1):
                    self.assertEqual(reference(n,k,fresh), solve(n,k,fresh), (n,k,fresh))

    def test_tables(self):
        for name, limit in [('results.csv',16), ('fresh.csv',14)]:
            with Path(__file__).with_name(name).open(encoding='utf-8-sig') as f:
                rows = list(csv.DictReader(f))
            self.assertEqual([(int(r['n']), int(r['k'])) for r in rows],
                             [(n,k) for n in range(1,limit+1) for k in range(1,n+1)])
            for row in rows:
                n,k,v,b,e = map(int, row.values())
                self.assertEqual((b,e),(bound(n,k),v-b))
                if n <= 10:
                    self.assertEqual(v, reference(n,k,name=='fresh.csv'))
                if name=='results.csv':
                    self.assertEqual(e>0,k==1 and n%2==0)
                    self.assertGreaterEqual(v,1+(n+k-1)//(k+1))
                    if k==1:
                        self.assertEqual(v,1+n//2)
                    if k==2:
                        self.assertEqual(v,exact_two(n))

    def test_two_front_lemma(self):
        # Check every possible unburned set and every pair, implicitly.
        for n in range(3, 14):
            mask = (1 << n)-1
            for u in range(1,mask):
                if u.bit_count()<3:
                    continue
                burnt = mask ^ u
                front = ((burnt<<1)|(burnt>>1)) & u
                bad = 0
                for i in range(n):
                    x = 1<<i
                    if x & u:
                        gain = front | ((x | x<<1 | x>>1) & u)
                        bad += gain.bit_count() < 3
                self.assertLessEqual(bad,1)

if __name__ == '__main__':
    unittest.main()
