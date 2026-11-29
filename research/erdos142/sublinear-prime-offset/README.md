# A sublinear correction at prime lengths

Let rₚ(n) be the largest size of a p-term arithmetic-progression-free subset of [1,n], with nonzero integer difference. At an odd prime p write w=p(p−1), b=(p−1)². A previous kernel-checked reduction identifies F(p), the first incompatible simultaneous prefix horizon, with the least n≥w satisfying rₚ(n)>b. We prove, with a Lean kernel verification, that

    F(p) = p(p−1) + o(p)  as p tends to infinity through primes.

Thus for every fixed ε>0 and all sufficiently large primes p, the lower bound (p−1)²+c in Maran, Reddy, Sharma and Tripathi's Theorem 2.1 is strict for all c≥(1+ε)p. The endpoint F(p) and the equivalence are specific to prime lengths. This result concerns intervals whose endpoint varies with p and leaves the fixed-length asymptotic question of Erdős #142 open. [Formal reduction](https://github.com/igor9silva/open-math-agents/blob/34ee3c5e29dc9f453b6fea90483347e432225fc5/research/erdos142/prime-first-horizons/lean/LimiarDeMaranNoPlato.lean) · [Maran et al., 2018](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

## Compressing the steps

Given δ>0, choose an integer L with 1/L<δ/3. Choose M so that φ(M!)/M!<δ/3, then fix Q=(LM)!. Such an M exists by Euler's product or the elementary harmonic bound in the linked Lean proof. For a large prime p>Q and each 2≤d<p, put t=gcd(d,Q) and u=d/t. There are fewer than δp distinct values of u for all sufficiently large p. Indeed, if t≥L then u≤p/L. Otherwise u is coprime to M!. If a prime ℓ≤M divided u, then tℓ would divide d. Since tℓ≤LM it would also divide Q, hence the gcd t, which is impossible. The count of u≤p coprime to M! is at most (p/M!+1)φ(M!), by periodicity. Each group u contains at most Q original steps since d=tu with t a divisor of Q. Moreover Q u is a common multiple of every step in the group, with quotient Q/t≤Q. [Elementary factorial sieve](https://github.com/igor9silva/open-math-agents/blob/9d87a10d96b77099aa49a946b9776cc909bbe460/research/erdos142/universal-prefix-deficit/lean/CrivoHarmonicoFatorial.lean)

## An incidence estimate

In the field of p elements, if X,Y,H are subsets and there is no solution of xy=h₁+h₂ with x∈X, y∈Y and h₁,h₂∈H, then

    |X| |Y| |H|² ≤ p³.

Consider the points P=Y×H and the lines z=xy−h indexed by (x,h)∈X×H. They have no incidences. For any collection of distinct nonvertical lines L, let f(v) count the lines through a point v. Then ∑f=p|L|, and ∑f²≤p|L|+|L|² because distinct lines meet at most once. It follows that ∑(f−|L|/p)²≤p|L|. Each point of P contributes (|L|/p)², giving |P||L|≤p³ (the empty case is immediate). This standard finite-field incidence bound is the only mixing estimate needed. [Vinh, finite-field incidence theorem](https://arxiv.org/abs/0711.4427)

## Assigning distinct missing columns

Fix 0<ε<1/4 and take j=⌊εp⌋. For sufficiently large p we have 3≤j≤p−2. Use the grouping above with δ=ε/16. Denote the set of groups by U, so |U|≤j/8 for all large p. Reserve columns 1 and 2. An available column is an integer b₀∈[3,j]. Join group u to b₀ if some integer a∈[1,2h], with h=⌊p/(4Q)⌋, satisfies

    b₀ ≡ −a Q u  (mod p).

Take a maximal matching and let U₀,B₀ be the unmatched groups and columns. At most |U| columns have been matched, so |B₀|≥j−2−|U|≥j/2. Set X={−(Q u)⁻¹ : u∈U₀}, Y=B₀, H={1,…,h} in the prime field. Distinct groups give distinct nonzero inverses because u<p and p>Q. A solution of xy=h₁+h₂ would give an edge between unmatched vertices, contradicting maximality. Hence |U₀|≤p³/(|B₀|h²). Since h≥p/(8Q) and j is proportional to εp, this is bounded by a constant depending only on Q and ε. Each unmatched group contains at most Q original steps. Thus the total number of exceptional steps is bounded independently of p.

Write down one point w−aQu for each matched group, in its assigned column. For any d=tu in that group the backward offset in units of d is aQ/t≤2hQ≤p/2. For every exceptional d choose a distinct still-unused column among 3,…,j and a multiplier l with

    1 ≤ l ≤ p−1−⌊j/d⌋,       −ld ≡ b₀ (mod p).

Multiplication by −d permutes the nonzero residues. There are at most ⌊j/d⌋≤j/2 excluded columns. Before any of these choices the unused columns number at least j−2−|U|−Q|U₀|>j/2 for all sufficiently large p. Thus a choice is always possible. Write down w−ld in its column. All chosen backward offsets are at most (p−1)d < w, so the points are positive. Their residues also make them different from the old multiples of p.

## The arithmetic progression check

Omit p,2p,…,(p−2)p. In column 1 omit w+1, and in column 2 omit w−(p−2). Use the chosen point in every matched or exceptional column. For every other column b₀∈[1,j], omit w+b₀. There is exactly one designated point in each such column. At most (p−2)+j points were omitted from [1,w+j], so at least b+1 remain.

Every p-term progression in [1,w+j] has step d≤p. At d=p its starting term is a column b₀∈[1,j]; all points of that residue in the interval are precisely the p terms, including the designated omission. At 1≤d<p the progression visits every residue modulo p, so it hits an old omitted multiple or contains w. If d=1 and the progression containing w continues past w, it contains w+1. If it ends at w, it contains w−(p−2). In both cases it hits a hole. For d≥2, at most ⌊j/d⌋ terms can follow w. Thus at least p−1−⌊j/d⌋ terms precede it. This number is at least ⌊p/2⌋ when j≤p−2. For a matched d it reaches w−(aQ/t)d. For an exceptional d it reaches the separately assigned w−ld. This proves rₚ(w+j)≥b+1, hence F(p)≤w+⌊εp⌋. The common optimum through w proves the complementary lower bound.

## An explicit bound

Let L = ⌊log₂(⌊log₂ p⌋)⌋. For primes with L ≥ 8192 the proof gives

    (F(p) − p(p−1)) L ≤ 4096 p.

Thus the offset is O(p/log log p). The threshold and constants are very large. To track them, fix an integer R ≥ 4, set M = 2^(256R) and Q = (64 R M)!. The harmonic sieve gives 64 R φ(M!) ≤ M!. In the finite matching criterion it suffices that p ≥ 16R(3 + 256 R Q³). This holds at p ≥ 2^(2^(2048R)), which gives F(p) ≤ w + ⌊p/R⌋. Taking R = ⌊L/2048⌋ yields the displayed estimate. [Explicit sieve threshold](lean/LimiarExplicitoNosPrimos.lean) · [Double logarithm and constants](lean/DoisLogaritmosNoPlatoPrimo.lean)

## Formal verification and sources

Lean 4.33.1 compiled the proofs, and leanchecker independently replayed the proof objects. The endpoint axiom reports contain propext, Classical.choice and Quot.sound. The manifest pins every imported community module by content hash. With a prepared [formal-conjectures checkout at 9097e2f](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53), its built Mathlib dependencies and the matching lake on your PATH, run the following command from this directory. The verifier checks each source hash, compiles into an empty temporary directory, and calls leanchecker on every module in dependency order.

    python3 verify.py /path/to/formal-conjectures

See [normalized_offset](lean/DesvioSublinearNosPrimos.lean), [strict_mixed_rows](lean/LinhasMistasEmEscalaLinear.lean), [double_log_offset](lean/DoisLogaritmosNoPlatoPrimo.lean), [the finite construction](lean/ConstrucaoComPassosAgrupados.lean), [grouped steps](lean/AgrupamentoDosPassos.lean) and [the incidence proof](lean/IncidenciaSomaProduto.lean). The covering bound and the incidence estimate have historical precedents. The contribution here is the use of grouped progression steps to locate the end of the prime plateau and deduce strictness in the mixed table. Historical priority for the application has not been established. These are post-marathon results.
