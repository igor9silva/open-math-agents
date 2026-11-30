# Simultaneous repairs for restored sites in one residue class

Fix an integer p ≥ 2, a positive step d coprime to p, and a finite set X of retained sites in [1,N], all in one residue class modulo p. A repair is a set of holes outside X that intersects every p-term progression of step d through any point of X. For this problem a progression always has p terms. The single-site, two-prescribed-column construction appears in 555tery’s research log 26, §1. The results here extend that construction to several retained sites and steps. [Research log 26](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7266280991) · [Discussion on the original project](https://github.com/lefttosolve2/open-math-agents/pull/116939#issuecomment-7265812644)

## Exact cost for one step

Let m = |X|. Join x to x+pd whenever both belong to X. The number of chains is c_d = |{x ∈ X : x+pd ∉ X}|, including isolated points as single chains. If both extreme progressions about every x fit in [1,N], the minimum is **m+c_d**. In interval coordinates the assumption is (p−1)d < x and x+(p−1)d ≤ N for every x. The same formula covers sites on different lines modulo d. [Exact fixed-step theorem](lean/ReparosEmTodasAsLinhas.lean)

For the lower bound, index the required blocks by b ∈ X ∪ (X+pd). Each block consists of b−td for 1 ≤ t < p. The leftmost or rightmost progression about a retained site forces a hole in that block. The blocks are pairwise disjoint. If y+td=b and y+t′d=b′ with b and b′ in the retained column, then t≡t′ modulo p. Coprimality and 1 ≤ t,t′ < p give t=t′ and b=b′. There are m+c_d blocks. A fixed choice of t for every b gives a repair of exactly that size, all in one physical column.

One can instead use **any prescribed m+c_d distinct columns** other than the retained column, at most one hole in each. This remains true when the interval clips either end of any orbit. To construct the repair, assign to each allowed column its unique backward offset t in {1,…,p−1}. Sort the blocks by b and assign the offsets in increasing order. At x the two candidate holes are x−t(x)d and x+(p−t(x+pd))d. A p-term progression through x must use one of them since t(x) ≤ t(x+pd). Keep the candidates lying in [1,N]. If every extreme progression fits, the lower bound forces the repair to use every prescribed column. [Prescribed physical columns with clipped endpoints](lean/ColunasLivresParaTodosOsCentros.lean)

For p=7, d=3 and X={32,39,53,74} in [1,100], the chains are 32→53→74 and the isolated site 39. One minimum repair is {29,33,44,48,59,77}. It uses all six other columns, once each. An independent enumeration by line gives 2,646 minimum repairs. [Finite verification](verify_orbits.py)

## More than one step

Let D be any finite set of positive steps coprime to p. The required budget for the separate single-step constructions is

    B = Σ_{d∈D} (m+c_d)
      = 2m|D| − |{(x,y) ∈ X² : y=x+pd for some d∈D}|.

If B distinct columns outside the retained column are available, **any** B such columns support a simultaneous repair for all steps in D. It places at most one hole in each supplied column and avoids all restored sites, including at the interval boundaries. Partition the columns into groups of sizes m+c_d and use the sorted construction in each group. The pair-counting identity counts each saving once. Further savings from a hole covering progressions of different steps are possible. The optimum for several steps and the leading constant of the prime plateau remain open. [Budget identity and simultaneous repair](lean/OrcamentoDeVariosPassos.lean)

## Classification and boundary cases on a line

In normalized coordinates take centers (j+1)p for j in a finite subset J of the nonnegative integers and assume the extreme windows fit. Every minimizer has exactly one hole kp+u(k) in each block k ∈ J ∪ (J+1), where 1 ≤ u(k) < p. The necessary and sufficient compatibility condition is u(j+1) ≤ u(j) at each retained center. An upward jump leaves a p-term window empty. Weak decrease ensures that every window through the center meets the left or right hole. [Classification of all minimizers](lean/TodosOsReparosMinimos.lean) · [Transfer to integer progressions](lean/ReparoExatoEmProgressoes.lean)

A consecutive run of m ≥ 1 centers has exactly **binom(p+m−1,m+1)** distinct minimizers. Its m+1 offsets form a weakly decreasing sequence in {1,…,p−1}. Lean identifies these sequences with multisets of size m+1 and proves the bijection with actual optimal hole sets. Distinct runs have disjoint blocks and can make these choices independently. Thus the product of the binomial factors gives the count for multiple runs. The single-run count and general compatibility criterion are formal theorems. The product statement here follows by multiplying independent choices. For p=7 two adjacent centers give 56 repairs of size 3, while two isolated centers give 441 repairs of size 4. [Bijection with the actual repairs](lean/NumeroDeReparosNumaCadeia.lean) · [Multiset count](lean/ContaSequenciasDeReparo.lean)

For a consecutive run on one line, let L and R be the available positions left and right of the extreme centers, each capped at p−1. In normalized coordinates the interval is [p−L,mp+R]. The unrestricted minimum, including clipped cases, is

    m−1 + 1_{L+R ≥ p−1} + 1_{L=R=p−1}.

One nonzero column always attains this count. The proof uses disjoint windows for the lower bounds and counts the eligible sites of a fixed column for the upper bounds. [Exact clipped theorem](lean/CustoDaCadeiaNasBordas.lean)

## Forbidden columns and the sharp horizon for distinct columns

Write the interval in zero-based coordinates as [0,qp+t), with 0 ≤ t < p. Fix a set T of permitted residues in [0,p). Every length-p window must meet a hole. Put s = |T| and b = |T ∩ [t,p)|. For q ≥ 1 and s ≥ 1, the unrestricted minimum and the number of distinct minimizing hole sets are

| Condition | Minimum | Number of minimizing sets |
| --- | --- | --- |
| b ≥ 1 | q | binom(b+q−1,q) |
| b = 0 | q+1 | binom(s+q,q+1) |

With q holes, the q disjoint full tiles each contain one. Their offsets are weakly decreasing, and every offset is at least t. These conditions also suffice. If b = 0, the last window forces a point in the partial tile. Completing that tile to length p preserves the window-hitting condition, giving the second row. If q = 0 the empty set is the unique minimum. If T is empty and q ≥ 1, even the first window cannot be hit. For a clipped run of m centers with margins L,R, take n = (m−1)p+L+R+1 and T = [0,p) ∖ {L}. Every full window then contains exactly one retained center. [Classification](lean/JanelasComColunasProibidas.lean) · [Count of actual sets](lean/ContagemDeColunasProibidas.lean) · [Both minimum formulas](lean/MinimoComColunasProibidas.lean)

If each allowed residue may be used **at most once**, the longest prefix [0,n) whose p-windows can all be hit has length **s p + min T**, for every nonempty T. At this length place the s offsets in decreasing order, one per tile. For a longer prefix, the first s tiles force all s columns to be used. Extending by one site would require every offset to exceed min T, or would force an additional whole tile. For example, p=7 and T={1,3,5} give n=22. Holes at {5,10,15} hit every 7-window at length 22, and length 23 is impossible with those three columns used once each. [Exact distinct-column horizon](lean/HorizonteDeColunasDistintas.lean)

## Physical windows, ordered fringe matching and the one-exception grid

Work in zero-based coordinates [0,N), with N=pd+t and 0≤t≤pd. Split the interval into a left fringe [0,t), a center [t,pd), and a right fringe [pd,N). A set H hits **every actual length-p progression of step d** precisely when each residue modulo d satisfies one of the following conditions.

* The residue contains a hole in the center.
* It contains a left hole x and a right hole y with **y−pd≤x**.

If a residue has no central hole, take its last left hole x. The progression starting at x+d forces a right hole by x+pd. Conversely the ordered pair hits every p-window in that residue. This characterization includes progressions starting between full-row boundaries. If t+d≤pd, let D be the number of residues failing both tests. The exact number of additions needed for this one direction is D. One new central site in each failed residue suffices. Even when deletions are allowed and the net size can increase by at most s, any repaired configuration differs at at least 2D−s sites. [Window equivalence](lean/BordasDeUmPasso.lean) · [Exact additive and edit bounds](lean/DefeitoExatoDeUmPasso.lean) · [555tery's full-row defect criterion, log 22](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7265651451)

For the prime-plateau parameters N=p(p−1)+j, 1≤j<p, choose d=p−s with 1≤s<p and t=p(s−1)+j≤pd. Assume H hits steps 1 and d, and |H|≤p+j−2. The two fringes admit a matching that leaves **at most j−1 holes on either side**. Each matched pair has x≡y (mod d) and y−pd≤x. The pairs can even use distinct residues. For any thresholds u(c), count left holes x with x<u(x mod d) and right holes y with y−pd<u(y mod d). The first count exceeds the second by at most j−1. Each residue may choose its own threshold. The allowance j−1 is sharp for every 1≤j<p under these hypotheses, already at d=p−1. These conclusions require no assumption about concentration in a column. [Ordered matching](lean/EmparelhamentoDasBordas.lean) · [Offset and prefix inequalities](lean/OrcamentoNasDuasBordas.lean) · [Sharpness](lean/ExcessoOtimoNasBordas.lean)

Apply this to the grid of multiples of b in [1,N] from 555tery's one-exception example. Let b be prime, p=b+g, g≥1, g²+2<b, j=g+2 and N=p(p−1)+j. The grid hits every feasible direction except b. Adding exactly **b−1** holes suffices for *all* directions and is optimal. Each optimal repair has one new site in the common window intersection of each missing residue. Writing v=g²+2 gives the number of optimal repairs

    b^v (b+1)^(b−1−v).

For p=13 and b=11 the grid has 14 holes in [1,160]. Ten additions suffice, and there are exactly **36,735,088,896** minimum repairs. Lean checks the general count. The original affordable budget is one above the initial grid size. Even covering just the exceptional step under that budget requires at least 2b−3 changed sites, counting both removals and additions. The leading-constant question remains open. The one-exception construction and additive lower bound come from 555tery. Their log 31 also observes that one common site per tested missing residue suffices in this length range. The results here give the exact multiplicity, the physical-window matching and its sharp offset bound. [555tery's obstruction](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271126720) · [555tery's log 31](https://github.com/555tery/quandle-orbit-series/issues/84#issuecomment-7271331508) · [Minimum-repair classification](lean/TodosOsReparosDaGrade.lean) · [Closed count](lean/ContagemDeResiduosNasBordas.lean) · [Complete nearby-grid theorem](lean/GradeDePrimosProximos.lean)

For an independent finite audit, enumerate all mark sets in intervals up to length 12 and solve the minimum-additions problem by dynamic programming over supersets. The script also tests the worst residue-dependent prefix thresholds in 165 affordable two-step examples and the product formula in 53 nearby-prime grids below 300.

    python3 verify_fringes.py

## Incidence across several steps

For an affordable transversal, the two end intervals of width (S−1)p+j must supply at least (S−j)(S−j+1)/2 incidences for the steps p−s, j<s≤S. Each prime-supported pair can account for at most two distinct primes exceeding p/2. Central residue collisions increase the necessary number of matching residues even at offsets s<j. The companion note gives the precise range, the ambient comparison, finite examples and the limitation from 555tery’s one-exception construction. [Statements and proofs](fringe-incidence.md)

    python3 verify_incidence.py

## Verification and context

Use Lean 4.33.1 with the pinned formal-conjectures build. Every module in the manifest is compiled from source and independently replayed by leanchecker. The endpoint axiom reports list propext, Classical.choice and Quot.sound. The two short numerical audits use Python’s standard library. [Pinned project](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53)

    python3 verify.py /path/to/formal-conjectures --jobs 3
    python3 verify_counts.py
    python3 verify_orbits.py

The line audit tests 3,072 interior profiles and 4,908 clipped cases by scanning the actual windows. It cross-checks 90 small instances by direct enumeration of all subsets at successive cardinalities. It checks the minimum and multiplicity on 17,930 arbitrary-palette instances and the distinct-column horizon on all 510 palettes of periods 1 through 8. The physical-coordinate audit tests 4,544 one-step profiles, including 1,583 with full interior room, 6,384 prescribed one-step allocations and 2,342 simultaneous allocations.

The equality between interval packing and piercing has a classical history. The contribution here is the explicit chain formula for this modular repair problem, its realization in prescribed physical columns, the simultaneous allocation, and kernel-checked proofs. Historical priority for these particular formulas is undetermined. Maran and coauthors study mixed van der Waerden numbers. The leading prime-plateau constant and the fixed-length asymptotic in Erdős #142 are separate open questions. [Tardos on interval piercing](https://www.renyi.hu/~tardos/2int.pdf) · [Maran et al., 2018](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf) · [Erdős #142](https://www.erdosproblems.com/142)
