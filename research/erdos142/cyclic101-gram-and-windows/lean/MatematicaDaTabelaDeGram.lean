import TestesDoCertificadoCiclico

/-! The finite tables imply a global upper bound for every four-term
progression-free subset of the prime cyclic group, by positivity of
the Gram form and the affine extension identities. -/
namespace Erdos142Gram101
open Finset Erdos142Gram Erdos142SignedLedger Erdos142AffinePatterns Erdos142Reduction
set_option maxHeartbeats 2500000
set_option maxRecDepth 100000

theorem gram_parts (q : K) (ok : gramPage q.val=true) :
    productTest q.val=true ∧ momentTest q.val=true ∧ orbitTest q.val=true ∧ gramBalance q.val=true := by
  simp only [gramPage,Bool.and_eq_true_iff] at ok
  tauto

theorem table_gram_nonneg (A : Finset K) (corrOk : correlationTest=true)
    (pages : ∀ q:Fin 101,gramPage q.val=true) :
    0 ≤ value (List.ofFn (fun q : Fin 101 => gramRow q.val)).flatten (fun i => count A (rep i)) := by
  let v (j : ℕ) (r : K) := factor j r.val
  let u (r : K) := wave r.val
  have v0 (j : ℕ) (hj : j∈range 50) : v j 0=0 := by
    have ok : allN 50 (fun i => decide (factor i 0=0))=true := by decide +kernel
    exact of_decide_eq_true (allN_true ok (mem_range.mp hj))
  have gram (r s : K) : (∑ j∈range 50,v j r*v j s)=product r.val s.val := by
    have ok := (gram_parts r (pages r)).1
    have eq := of_decide_eq_true (allN_true (f:=fun t => decide
      (product r.val t = sumN 50 (fun j => factor j r.val * factor j t))) ok (ZMod.val_lt s))
    simpa only [sumN_eq,v] using eq.symm
  have cor (d : K) : autocorr u d=correlation d.val := by
    have eq := of_decide_eq_true (allN_true (f:=fun t => decide
      (correlation t = sumN 101 (fun x => wave x * wave ((x+t)%101)))) corrOk (ZMod.val_lt d))
    simpa only [autocorr,u,ZMod.val_add,←sumK] using eq.symm
  have weight (q b : K) :
      (∑ r : K,(∑ j∈range 50,v j r*v j (r*q))*autocorr u (r*b))=moment q.val b.val := by
    have ok := (gram_parts q (pages q)).2.1
    have eq := of_decide_eq_true (allN_true (f:=fun t => decide
      (moment q.val t = sumN 101 (fun r => product r ((r*q.val)%101) * correlation ((r*t)%101)))) ok (ZMod.val_lt b))
    simpa only [gram,cor,ZMod.val_mul,←sumK] using eq.symm
  have aff (q b : K) :
      count A (rep (tag (gramMap q.val b.val)))=count A (pair 1 0 ∪ pair q b) := by
    have ok := (gram_parts q (pages q)).2.2.1
    have eq := allN_true (f:=fun t => witness rep (pair 1 0 ∪ pair (q.val:K) (t:K)) (gramMap q.val t))
      ok (ZMod.val_lt b)
    simpa only [ZMod.natCast_zmod_val] using count_of_witness rep A _ _ eq
  have positive := gram_certificate (range 50) A v u v0
  rw [value_rows]
  simp only [gramRow,value_row]
  change 0 ≤ ∑ q:K,∑ b:K,moment q.val b.val * count A (rep (tag (gramMap q.val b.val)))
  simpa only [weight,aff] using positive

theorem value_cons (t : Term 437) (ts : List (Term 437)) (z : Shape → ℤ) :
    value (t::ts) z = t.2*z t.1+value ts z := by simp [value]

theorem table_extensions_zero (A : Finset K) (sz : A.card=44) (j : Fin 20)
    (checked : extPage j=true) : value (extRow j) (fun i => count A (rep i))=0 := by
  let h := multiplier (j.val+2)
  let s := rep (baseTag j)
  have ok := (Bool.and_eq_true_iff.mp checked).1
  have aff (x : K) : count A (rep (tag (extMap j.val x.val)))=count A (insert x s) := by
    have eq := allN_true (f:=fun t => witness rep (insert (t:K) (rep (baseTag j))) (extMap j.val t))
      ok (ZMod.val_lt x)
    simpa only [ZMod.natCast_zmod_val,s] using count_of_witness rep A _ _ eq
  rw [extRow, value_cons, value_row]
  change 44*h*count A s + (∑ x:K,(-h)*count A (rep (tag (extMap j.val x.val))))=0
  simp only [aff,←mul_sum,extension_all,sz]
  norm_num
  <;> ring


#print axioms table_gram_nonneg
#print axioms table_extensions_zero
end Erdos142Gram101
