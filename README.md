# Additive functions with bounded first differences

Suppose a real-valued arithmetic function satisfies $f(ab)=f(a)+f(b)$ for coprime positive integers $a,b$ and its consecutive differences are bounded. Then there is a real number $c$ such that $f(n)=c\log n+O(1)$.

This is [Erdős problem 491](https://www.erdosproblems.com/491). E. Wirsing proved it in *A characterization of log n as an additive arithmetic function*, Symposia Mathematica (1970), 45–57. The formal statement and the last step of this proof are in [Wirsing.lean](Wirsing.lean), theorem `Erdos491.erdos_491`.

## Verify

Install [Elan](https://github.com/leanprover/elan) and run the following in the repository root.

```sh
lake exe cache get
lake build Wirsing
lake env lean Wirsing.lean
```

The toolchain is Lean 4.36.0. The last command prints the axioms of the main theorem. The expected list is `[propext, Classical.choice, Quot.sound]`.

## Proof

The first step gives logarithmic growth. For every $n\ge 2$ choose the largest odd $k$ with $2k\le n$. Moving at most three steps reaches $2k$, where additivity gives $f(2k)=f(2)+f(k)$. Induction now bounds $|f(n)|$ by a constant times $\log n$.

[Mean.lean](Wirsing/Mean.lean) constructs a positive normalized mean $M$ on bounded sequences invariant under every dilation $N\mapsto aN$ with $a$ a positive integer. At stage $n$ take the average over all products of $n$ with $1^{e_1}\cdots n^{e_n}$ for $0\le e_i<n$. Once $n\ge a$, the difference under dilation by $a$ telescopes in the coordinate $e_a$. Taking an ultrafilter limit gives the required invariance. The linear map in Lean is extended to all sequences for convenience. Order estimates and dilation invariance are proved with boundedness hypotheses.

[PrimeMean.lean](Wirsing/PrimeMean.lean) applies this mean to weighted sums over primes.

$$
\mu(u) = M_N\left(\frac1N\sum_{p\le N}u(p)\log p\right).
$$

Mathlib's prime number theorem for arithmetic progressions gives each reduced residue class modulo $q$ weight $1/\varphi(q)$. The Chinese remainder theorem gives independence at coprime moduli. Put $c=\mu(p\mapsto f(p)/\log p)$, $g(n)=f(n)-c\log n$, and $h(p)=f(p)/\log p-c$ on primes. Then $\mu(h)=0$ and $|h|\le K$ for a fixed $K$.

[Estimates.lean](Wirsing/Estimates.lean) replaces $g(n)$ by $A(n)=\sum_{p\mid n}g(p)$ in long averages. The error comes from repeated prime factors. The excess $\log n-\sum_{p\mid n}\log p$ has bounded average over every fixed reduced progression. The bound is uniform in the progression, though the starting point for the estimate can depend on it.

[Progressions.lean](Wirsing/Progressions.lean) compares the sums of $A$ on $qk+1$ and $k+1$ for a prime $q$ and $0\le k<N$. The two counts of multiples of a prime $p\le N$ differ by at most one when $p\ne q$. The exceptional prime $q$ is estimated separately. Larger prime divisors of $qk+1$ have a complementary factor $a<q$ satisfying $ap\equiv1\pmod q$. Dilation invariance allows us to change the cutoff in the prime mean. We obtain

$$
g(q)=\mu(V_q h)+O(1),\qquad
V_q(p)=\sum_{1\le a<q}\frac qa\,\mathbf{1}_{ap\equiv1\pmod q},
$$

with an error bound independent of $q$.

[Bessel.lean](Wirsing/Bessel.lean) centers each weight by setting $U_q=V_q-\mu(V_q)$. For distinct primes $q,r$ we have $\mu(U_q U_r)=0$, and $\mu(U_q^2)=O(q)$. For every fixed positive integer $m$ let $Z$ be the sum of the $U_q$ for primes $q\le mN$, each with the sign of $\mu(U_q h)$. Expand $\mu((Nh-Z)^2)\ge0$. Orthogonality removes the cross terms in $Z^2$. Using the sparsity of the primes gives

$$
\sum_{q\le mN,\ q\text{ prime}} |g(q)|\le (K^2+1)N
$$

for all sufficiently large $N$, with the same coefficient for every $m$.

Finally take $m>1$ and compare $m^2 k+m+1$ with $mk+1$. By additivity, $g(m(mk+1))=g(m)+g(mk+1)$. The next integer is $m^2k+m+1$, so the bounded differences control the error. The two progressions have the same excluded primes. For each other prime their counts of multiples differ by at most one. The preceding bound with multiplier $m^2$ therefore controls their difference of averages by a constant independent of $m$. This bounds $|g(m)|$ uniformly and proves the result.

## Sources

The statement is adapted under the [Apache License 2.0](LICENSE) from [Formal Conjectures, Erdős 491](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/ErdosProblems/491.lean). That collection links [an earlier formalization](https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos491.lean#L34). The Lean argument here was developed independently.
