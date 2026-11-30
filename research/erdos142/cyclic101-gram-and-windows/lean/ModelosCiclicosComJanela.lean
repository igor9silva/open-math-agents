import TestesDoCertificadoCiclico
import JanelaDeIncidenciasAfins

/-! A certificate can combine one translation-invariant Gram form with
one bounded local polynomial. The affine witnesses are shared across
different cardinalities and choices of integer coefficients. -/
namespace Erdos142WindowBound
open Finset Erdos142Gram101 Erdos142Gram Erdos142SignedLedger Erdos142AffinePatterns Erdos142Reduction
open Erdos142LocalMoments
set_option maxHeartbeats 2300000
set_option maxRecDepth 100000

structure Model where
  target : ℕ
  wave : ℕ → ℤ
  factor : ℕ → ℕ → ℤ
  product : ℕ → ℕ → ℤ
  correlation : ℕ → ℤ
  moment : ℕ → ℕ → ℤ
  multiplier : ℕ → ℤ
  residual : Shape → ℤ
  pieces : List Piece

def Model.squares (D : Model) (q : ℕ) : List (Term 437) :=
  List.ofFn (fun b : Fin 101 => (tag (gramMap q b.val),D.moment q b.val))
def Model.extensions (D : Model) (j : Fin 20) : List (Term 437) :=
  let h := D.multiplier (j.val+2)
  (baseTag j,(D.target:ℤ)*h)::List.ofFn (fun x : Fin 101 => (tag (extMap j.val x.val),-h))
def Model.singles (D : Model) : List (Term 437) :=
  (0,-D.multiplier 0)::(20,-D.multiplier 1)::List.ofFn (fun i : Shape => (i,-D.residual i))
def Model.other (D : Model) := D.singles ++ localLedger D.pieces
def Model.allTerms (D : Model) :=
  (List.ofFn (fun q : Fin 101 => D.squares q.val)).flatten ++
    (List.ofFn D.extensions).flatten ++ D.other

def Model.zeroRow (D : Model) := allN 50 (fun j => decide (D.factor j 0=0))
def Model.corrTest (D : Model) := allN 101 (fun d => decide
  (D.correlation d=sumN 101 (fun x => D.wave x*D.wave ((x+d)%101))))
def Model.mulTest (D : Model) (r : ℕ) := allN 101 (fun s => decide
  (D.product r s=sumN 50 (fun j => D.factor j r*D.factor j s)))
def Model.sumTest (D : Model) (q : ℕ) := allN 101 (fun b => decide
  (D.moment q b=sumN 101 (fun r => D.product r ((r*q)%101)*D.correlation ((r*b)%101))))

theorem squares_nonneg (D : Model) (A : Finset K) (zero : D.zeroRow=true) (corrOk : D.corrTest=true)
    (mulOk : ∀ q:Fin 101,D.mulTest q.val=true) (sumOk : ∀ q:Fin 101,D.sumTest q.val=true)
    (orbits : ∀ q:Fin 101,orbitTest q.val=true) :
    0 ≤ value (List.ofFn (fun q : Fin 101 => D.squares q.val)).flatten (fun i => count A (rep i)) := by
  let v (j : ℕ) (r : K) := D.factor j r.val
  let u (r : K) := D.wave r.val
  have v0 (j : ℕ) (hj : j∈range 50) : v j 0=0 :=
    of_decide_eq_true (allN_true (f:=fun i => decide (D.factor i 0=0)) zero (mem_range.mp hj))
  have gram (r s : K) : (∑ j∈range 50,v j r*v j s)=D.product r.val s.val := by
    have eq := of_decide_eq_true (allN_true (f:=fun t => decide
      (D.product r.val t = sumN 50 (fun j => D.factor j r.val * D.factor j t))) (mulOk r) (ZMod.val_lt s))
    simpa only [sumN_eq,v] using eq.symm
  have cor (d : K) : autocorr u d=D.correlation d.val := by
    have eq := of_decide_eq_true (allN_true (f:=fun t => decide
      (D.correlation t = sumN 101 (fun x => D.wave x * D.wave ((x+t)%101)))) corrOk (ZMod.val_lt d))
    simpa only [autocorr,u,ZMod.val_add,←sumK] using eq.symm
  have weight (q b : K) :
      (∑ r : K,(∑ j∈range 50,v j r*v j (r*q))*autocorr u (r*b))=D.moment q.val b.val := by
    have eq := of_decide_eq_true (allN_true (f:=fun t => decide
      (D.moment q.val t = sumN 101 (fun r => D.product r ((r*q.val)%101) * D.correlation ((r*t)%101))))
      (sumOk q) (ZMod.val_lt b))
    simpa only [gram,cor,ZMod.val_mul,←sumK] using eq.symm
  have aff (q b : K) :
      count A (rep (tag (gramMap q.val b.val)))=count A (pair 1 0 ∪ pair q b) := by
    have eq := allN_true (f:=fun t => witness rep (pair 1 0 ∪ pair (q.val:K) (t:K)) (gramMap q.val t))
      (orbits q) (ZMod.val_lt b)
    simpa only [ZMod.natCast_zmod_val] using count_of_witness rep A _ _ eq
  have positive := gram_certificate (range 50) A v u v0
  rw [value_rows]
  simp only [Model.squares,value_row]
  change 0 ≤ ∑ q:K,∑ b:K,D.moment q.val b.val * count A (rep (tag (gramMap q.val b.val)))
  simpa only [weight,aff] using positive

theorem value_cons (t : Term 437) (ts : List (Term 437)) (z : Shape→ℤ) :
    value (t::ts) z = t.2*z t.1+value ts z := by simp [value]

theorem extension_zero (D : Model) (A : Finset K) (sz : A.card=D.target) (j : Fin 20)
    (ok : extTest j=true) : value (D.extensions j) (fun i => count A (rep i))=0 := by
  let h := D.multiplier (j.val+2)
  let s := rep (baseTag j)
  have aff (x : K) : count A (rep (tag (extMap j.val x.val)))=count A (insert x s) := by
    have eq := allN_true (f:=fun t => witness rep (insert (t:K) (rep (baseTag j))) (extMap j.val t))
      ok (ZMod.val_lt x)
    simpa only [ZMod.natCast_zmod_val,s] using count_of_witness rep A _ _ eq
  rw [Model.extensions,value_cons,value_row]
  change (D.target:ℤ)*h*count A s + (∑ x:K,(-h)*count A (rep (tag (extMap j.val x.val))))=0
  simp only [aff,←mul_sum,extension_all,sz]
  ring

theorem exclude (D : Model) (A : Finset K) (safe : Free A) (bound : ℤ)
    (pos : ∀ T:Finset K,0 ≤ value (List.ofFn (fun q : Fin 101 => D.squares q.val)).flatten
      (fun i => count T (rep i)))
    (extOk : ∀ j,extTest j=true)
    (window : ∀ T:Finset K,Free T → -bound*10100 ≤ value (localLedger D.pieces) (fun i => count T (rep i)))
    (cancel : ∀ z:Shape→ℤ,value D.allTerms z=0)
    (gap : (∑ i,max 0 (D.residual i)) < -D.multiplier 0-bound) :
    A.card<D.target := by
  by_contra! large
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s:=A) large
  have safeT : Free T := fun a d nz ⟨h0,h1,h2,h3⟩ => safe a d nz ⟨sub h0,sub h1,sub h2,sub h3⟩
  let z (i : Shape) := count T (rep i)
  have squares := pos T
  have localBound := window T safeT
  have closed := cancel z
  have zero : value (List.ofFn D.extensions).flatten z=0 := by
    rw [value_rows]
    exact sum_eq_zero (fun j _ => extension_zero D T sz j (extOk j))
  have emptyRep : rep 0=∅ := by decide +kernel
  have apRep : rep 20=({0,1,2,3}:Finset K) := by decide +kernel
  have empty : z 0=10100 := by simp only [z,emptyRep,count_empty]
  have ap : z 20=0 := by simp only [z,apRep,count_ap T safeT]
  have single : value D.singles z = -D.multiplier 0*10100 - ∑ i,D.residual i*z i := by
    rw [Model.singles,value_cons,value_cons,value_row]
    change (-D.multiplier 0)*z 0+((-D.multiplier 1)*z 20+∑ i:Shape,(-D.residual i)*z i)=_
    simp only [empty,ap,neg_mul,sum_neg_distrib,mul_zero,zero_add,sub_eq_add_neg]
  have upper := signed_bound univ z D.residual 10100 (fun i _ => count_range T (rep i))
  rw [Model.allTerms,value_append,value_append,zero,Model.other,value_append,single] at closed
  change 0 ≤ value (List.ofFn (fun q : Fin 101 => D.squares q.val)).flatten z at squares
  change -bound*10100 ≤ value (localLedger D.pieces) z at localBound
  omega

#print axioms exclude
end Erdos142WindowBound
