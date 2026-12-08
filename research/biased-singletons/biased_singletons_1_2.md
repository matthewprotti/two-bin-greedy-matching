# Breaking the two-bin matching tie with biased singleton arrivals

**Draft for the two-bin matching project of Matthew Protti, Independent Researcher · 8 December 2026**  
Research note with a direct proof and an exact finite check. Independent expert review and a Lean formalization are pending.

At capacities $(1,2)$, two greedy matching algorithms have the same matching-size distribution for every prescribed degree word when singleton neighborhoods are uniform. How does that tie change when one bin is more popular? The exact answer depends on a single workload pattern. [Uniform-singleton classification, Theorem 2](https://github.com/matthewprotti/two-bin-greedy-matching/blob/7d9e7a35eb588552c44ab5daa448650ccea91cd9/paper/manuscript.md)

## Model

Bin $A$ has capacity one and bin $B$ has capacity two. Each singleton job $S$ independently names $A$ with probability $p\in[0,1]$ and $B$ otherwise. Each flexible job $F$ names both bins. A job takes one unit in an available named bin, or is rejected if all its named bins are full. RANDOM-VERTEX (RV) chooses uniformly among available named bins, using fresh randomness. RANKING (RK) draws a single uniform priority order on the bins and always uses the highest-priority available named bin. All neighborhood and algorithmic draws are independent, apart from RK's reuse of its priority. Degree-zero jobs can be deleted. The word is fixed independently of the draws. [Background on the greedy rules](https://doi.org/10.1287/stsy.2021.0082)

## The exact tail gap

Write $M$ for the number accepted, $q=1-p$, and $\Delta_K(w)=\Pr_{\mathrm{RV}}(M\ge K)-\Pr_{\mathrm{RK}}(M\ge K)$ for an integer threshold $K$. For every finite word, including the empty word,

$$
\Delta_K(w)=
\begin{cases}
(q^m-p^m)/4 & K=3,\quad w=F F S^m,\quad m\ge1,\\
0 & \text{otherwise}.
\end{cases}
$$

Here $w$ denotes the word after deletion of its zero-degree jobs. Consequently, RV stochastically dominates RK on **every** word if and only if $p\le 1/2$. RK stochastically dominates RV on every word if and only if $p\ge 1/2$. At $p=1/2$ every tail agrees. The three-job word $FFS$ witnesses strictness on either side, with gap $(1-2p)/4$ at $K=3$.

**Proof.** Call a choice contested when a flexible job arrives with both bins available. Until the first contested choice, assignments and rejections are fixed by the singleton neighborhoods. Couple RV's first fair choice to RK's fair priority. If the first positive-degree job is a singleton, it either fills $A$ or leaves one vacancy in each bin. In either case at most one subsequent choice can be contested. If the word starts $FS$, the first flexible job either fills $A$ or leaves one vacancy in each bin. The singleton in the latter case fills one of those bins. A rejection in the former case cannot reopen $A$. Thus there is again at most one contested choice. Both algorithms agree under the coupling in all these cases, including shorter prefixes.

It remains to consider a word starting $FF$. Both jobs are accepted and exactly one vacancy is left. Under RV, that vacancy is in $A$ precisely when both choices went to $B$, with probability $1/4$. Under RK, it is in $A$ precisely when $B$ has higher priority, with probability $1/2$. Any later flexible job ensures that all three units are filled. An empty suffix gives two acceptances. For a suffix $S^m$ with $m\ge1$, the chance to fill a vacancy in $A$ is $1-q^m$, and the chance to fill a vacancy in $B$ is $1-p^m$. Therefore the difference in the probabilities of filling the last unit equals

$$
(1/4-1/2)(1-q^m)+(3/4-1/2)(1-p^m)=(q^m-p^m)/4.
$$

Both algorithms accept at least two jobs on this prefix, so only $K=3$ can differ. The sign of $q^m-p^m$ proves the dominance claims, including the deterministic endpoints $p=0,1$. $\square$

## Uniform random arrivals

Now independently permute a fixed multiset of jobs uniformly. Removing degree-zero jobs leaves a uniform order on the positive-degree jobs. All averaged gaps vanish unless there are exactly two flexible jobs, $m\ge1$ singletons and $K=3$. The two flexible positions are uniformly distributed among $\binom{m+2}{2}$ pairs. Only the first pair contributes, so

$$
\overline\Delta_3=\frac{(1-p)^m-p^m}{4\binom{m+2}{2}}.
$$

In particular the same dominance classification holds for universality over random-order multisets. For two flexible jobs and one singleton at $p=3/4$, the fixed-order gap on $FFS$ is $-1/8$ and the random-order gap is $-1/24$.

## Reproduction and scope

From this note's directory run `python3 verify_biased_singletons_1_2.py`. The verifier advances probability mass over occupied capacities and RK's fixed priority using exact rational arithmetic. It compares both formulas with the resulting distributions for all 2,047 positive-degree words through length ten at nine biases $p=0,1/8,\ldots,1$. This gives 92,115 threshold checks and 594 random-order multiset checks. The finite test is a separate check of the direct proof above. The result covers capacities $(1,2)$ and independent, equally biased singletons. General capacities and dependent neighborhoods remain outside its scope.

This extension and its computational check were developed with ChatGPT. No claim of publication priority is made.
