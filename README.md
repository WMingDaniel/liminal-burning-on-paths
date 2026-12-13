# Liminal burning on paths

**Research note · Lean 4.19.0 checked proofs under persistent eligibility · not peer reviewed**  
[中文研究笔记](PROOFS.zh-CN.md) · [English proofs](PROOFS.md) · [Exact minimax data](results.csv)

This repository studies the question following Corollary 14 in [Bonato, Marbach, Marcoux and Mishura, *Between burning and cooling: liminal burning on graphs*](https://arxiv.org/pdf/2505.10727#page=10), [Discrete Mathematics 349 (2026), 115198](https://doi.org/10.1016/j.disc.2026.115198).

We use persistent eligibility. Every revealed vertex that is still unburned remains selectable. This convention matters. See the rules in the proofs before comparing values.

| Scope | Result in this note |
|---|---|
| $k=1$ | The known cooling number gives a counterexample on every even path if the question includes this case. |
| $k=2$ | We derive an exact formula for every path, with two small exceptions to the main expression. |
| General $k$ | A boundary strategy followed by ordinary burning gives the leading term for fixed $k$. |
| $k\ge 3$ | The proposed additive bound is **not settled here**. No violation appeared for $3\le k\le n\le 16$. |

$$
b_2(P_n)=1+\left\lceil\frac{n-1}{3}\right\rceil+\mathbf{1}_{\{4,7\}}(n).
$$

For every fixed positive integer $k$ the bounds in the note imply

$$
\lim_{n\to\infty}\frac{b_k(P_n)}{n}=\frac{1}{k+1}.
$$

## Lean verification

Run `python verify.py` with Lean 4.19.0 on PATH, or supply an absolute path to the Lean executable as an argument. Only Lean core is used. The script builds both modules in a fresh directory and checks eight axiom reports. [PathGame.lean](PathGame.lean) defines the game and proves the exact two-choice result. [General.lean](General.lean) proves the two-phase bound and the fixed-parameter limit using integer inequalities. See the [verification log](lean-check.txt) and [中文核验说明](LEAN.zh-CN.md). These checks concern the stated rules and make no claim of originality.

## Reproduce

Use Python 3.10 or later. No third-party packages are required. Run in this directory.

~~~sh
python -B -m unittest -v
python solve.py --limit 16 > reproduced.csv
python solve.py --limit 14 --fresh > reproduced-fresh.csv
~~~

The solver enumerates every legal reveal set, minimizes over source choices, and maximizes over reveals. It caches states and skips remaining source choices once the current reveal cannot improve the maximizer's best value. Runtime and memory grow rapidly. The files contain one row per pair with $1\le k\le n$. The column `excess` is the computed value minus the proposed bound. A positive entry is a violation under that table's rules.

* [results.csv](results.csv) uses persistent eligibility. The check for $k=2$ covers $2\le n\le16$.
* [fresh.csv](fresh.csv) restricts sources to newly revealed vertices. This comparison variant is different from the main model.
* [test_game.py](test_game.py) independently implements the round order with sets and no pruning. It cross-checks both solvers through order 10, checks table structure and the stated small cases, and checks the local two-choice lemma through order 13. For a full table check, regenerate both CSV files and compare their rows with the committed files.

## Status and attribution

These are AI-assisted arguments and computations prepared for independent review. No priority claim is made. The $k=1$ observation follows from known work. In particular, the exception does not refute a version restricted to $k\ge2$. Corrections to the model, proofs or attribution are welcome.
