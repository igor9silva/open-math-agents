import ExtremosDaCadeiaDiagonal
import CertificadoDeAfinidade

/-! A block of affine singleton rows is contained in an explicitly charged
window of original rows, including when the diagonal runs into an endpoint. -/
namespace Erdos142Diagonal
open Finset Erdos142PrimeRigidity Erdos142MissingSites
set_option maxHeartbeats 2600000

theorem affine_window {p j u T : ℕ} {H : Finset ℕ} {col : ℕ → ℕ}
    (p8 : 8 ≤ p) (jq : 4*j ≤ p) (big : 2^40 ≤ T)
    (fit : H⊆Icc 1 ((p-1)*p+j)) (hit : hits p ((p-1)*p+j) H) (budget : H.card ≤ p+j-2)
    (room : (u+T)*p ≤ (p-1)*p+j) (run : SingletonRun p u T H col)
    (affine : ∀ i,i<T → (col i:ℤ)=col 0+(i:ℤ)*((col 1:ℤ)-col 0)) :
    ∃ v B,T ≤ B ∧ v+B < p ∧ v ≤ u ∧ u+T ≤ v+B+1 ∧
      B ≤ (6+4*rowSurplus p v (B+1) H)*bits p := by
  let q := col 0-col 1
  let b := p-q
  let z := u*p+col 0
  have pp : 0 < p := by omega
  have down := (run_trace pp room hit run).decreasing 0 1 (by decide) (by omega)
  have natSlope (i : ℕ) (hi : i<T) : col i+i*q=col 0 := by
    have eq := affine i hi
    have cq : (q:ℤ)=(col 0:ℤ)-col 1 := by dsimp [q];rw [Int.natCast_sub down]
    have v : (col i:ℤ)+(i:ℤ)*q=col 0 := by rw [cq];linarith only [eq,show (i:ℤ)*((col 1:ℤ)-col 0) = -((i:ℤ)*((col 0:ℤ)-col 1)) by ring]
    exact_mod_cast v
  have four := natSlope 4 (by omega)
  have startBound := run.columns 0 (by omega)
  have small : 4*q ≤ p := by omega
  have bp : 0<b := by dsimp [b];omega
  have length_ : q+b=p := by dsimp [b];omega
  have siteEq (i : ℕ) (hi : i<T) : z+i*b=(u+i)*p+col i := by
    have slope := natSlope i hi
    have eq := congrArg (i*·) length_
    rw [Nat.mul_add] at eq
    rw [Nat.add_mul];dsimp only [z];omega
  have initial : Chain H z b T := fun i hi => siteEq i hi ▸ run_site run hi
  obtain ⟨a,B,m,offset,span,a1,chain,keptL,keptR⟩ := extend_chain fit bp (by omega) initial
  have large : 2^40 ≤ B := by omega
  obtain ⟨Bp,dir⟩ := orient_chain p8 length_ bp (by omega) jq small fit hit budget chain
  let last := a+(B-1)*b
  have cap : last ≤ (p-1)*p+j := (mem_Icc.mp (fit (chain (B-1) (by omega)))).2
  have between (i : ℕ) (hi : i<T) : (u+i)*p+col i∈Icc a last := by
    have upper := Nat.mul_le_mul_right b (show m+i ≤ B-1 by omega)
    rw [Nat.add_mul] at upper
    rw [←siteEq i hi,offset];exact mem_Icc.mpr ⟨by omega,by dsimp only [last];omega⟩
  have produce {l : ℕ} (pos : 0<l) (left_ : l≤a) (r : last≤l+B*p)
      (end_ : l+B*p≤(p-1)*p+j) (fee : B≤(6+4*rowSurplus p (row p l) (B+1) H)*bits p) :
      ∃ v B,T ≤ B ∧ v+B<p ∧ v≤u ∧ u+T≤v+B+1 ∧ B≤(6+4*rowSurplus p v (B+1) H)*bits p := by
    have covered (i : ℕ) (hi : i<T) : row p l ≤ u+i ∧ u+i < row p l+(B+1) := by
      have loc := mem_Icc.mp (between i hi)
      have res := in_row_span pp pos (mem_Icc.mpr ⟨left_.trans loc.1,loc.2.trans r⟩)
      simpa only [run_row pp run hi] using res
    have first_ := covered 0 (by omega)
    have final_ := covered (T-1) (by omega)
    have upper : l+B*p ≤ p*p := by
      have eq : (p-1)*p+p=p*p := by rw [←Nat.succ_mul,show (p-1).succ=p by omega]
      omega
    have lt : row p (l+B*p)<p := (Nat.div_lt_iff_lt_mul pp).mpr (by omega)
    rw [rows_touched pp pos] at lt
    exact ⟨_,_,by omega,lt,by omega,by omega,fee⟩
  rcases dir with left_|right_
  · let x := a-b
    let l := x-q*B
    have xlow : q*B<x := by dsimp only [x];omega
    have xpos : 0<l := by dsimp only [l];omega
    have bottom : x+b=a := by dsimp only [x];omega
    have rightEnd : x+B*b=last := by
      have mul := congrArg (·*b) (show B-1+1=B by omega)
      rw [Nat.succ_mul] at mul;dsimp only [last];omega
    have dim := congrArg (B*·) length_
    rw [Nat.mul_add,Nat.mul_comm B q] at dim
    have width : l+B*p=last := by dsimp only [l];omega
    have holes (i : ℕ) (hi : i∈Icc 1 B) : x+i*b∈H := by
      obtain ⟨i1,iB⟩ := mem_Icc.mp hi
      have one := congrArg (·*b) (show i-1+1=i by omega)
      rw [Nat.succ_mul] at one
      rw [show x+i*b=a+(i-1)*b by omega];exact chain _ (by omega)
    have charge := diagonal_length length_ bp large Bp xlow (rightEnd ▸ cap) keptL hit holes
    apply produce xpos (by dsimp only [l,x];omega) (by omega) (by omega) charge
  · have order := Nat.mul_le_mul (show B-1 ≤ B by omega) (show b≤p by omega)
    apply produce a1 (le_refl a) (by dsimp only [last];omega) right_
      (reverse_charge length_ bp large Bp fit hit right_ keptR chain)

#print axioms affine_window
end Erdos142Diagonal
