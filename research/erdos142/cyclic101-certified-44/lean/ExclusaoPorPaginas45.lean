import ModeloLocal45
import PositividadePorPaginas
namespace Erdos142PolyCertificate45
open Erdos142Polynomial Finset Erdos142AffineMoments Erdos142AffinePatterns Erdos142AffineDual Erdos142BitSliced Erdos142Reduction
private instance : Fact (Nat.Prime 101) := ⟨by decide⟩
set_option maxHeartbeats 2500000
private theorem clean {A : Finset K} (hA : Free A) (p : K × K) (nz : p.1≠0)
    (s : ℕ × ℕ) (hd : (s.2:K)≠0) :
    ¬(mark A p s.1=true ∧ mark A p (s.1+s.2)=true ∧
      mark A p (s.1+2*s.2)=true ∧ mark A p (s.1+3*s.2)=true) := by
  obtain ⟨a,d⟩ := s
  rintro ⟨h0,h1,h2,h3⟩
  simp only [mark,decide_eq_true_eq,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h0 h1 h2 h3
  apply hA (p.1*(a:K)+p.2) (p.1*(d:K)) (mul_ne_zero nz hd)
  exact ⟨h0,by convert h1 using 1 <;> ring,by convert h2 using 1 <;> ring,by convert h3 using 1 <;> ring⟩

theorem excludes_pages (e : Expr) (rep : ℕ→Finset K) (d : ℕ) (tag : ℕ→Label) (rs : Runs)
    (valid : e.valid rep d=true) (modelValid : (model tag).valid rep d=true)
    (balance : ∀ i<d,e.weightAt i=(model tag).weightAt i)
    (fit : e.fits 17=true) (runs : ∀ s∈rs,s.1+3*s.2<17 ∧ (s.2:K)≠0)
    (check : ∀ page : Fin 8,pageTest 14 3 page 22 1702661 rs e=true)
    (neg : e.offset=2491650) {A : Finset K} (safe : Free A) : A.card≤44 := by
  by_contra! big
  obtain ⟨T,sub,sz⟩ := exists_subset_card_eq (s:=A) (show 45≤A.card by omega)
  have free : Free T := fun a d nz ⟨h0,h1,h2,h3⟩ => safe a d nz ⟨sub h0,sub h1,sub h2,sub h3⟩
  have each (u v : K) (nz : u≠0) : 0≤7+e.value (mark T (u,v)) := by
    have l := lowerPaged 14 3 22 1702661 rs e fit (fun s h => (runs s h).1) check (mark T (u,v))
      (fun s h => clean free (u,v) nz s (runs s h).2)
    have c : number (List.ofFn (fun i : Fin (22+1) => (1702661:ℕ).testBit i.val))=1702661 := by decide +kernel
    simp only [padded,Expr.value,Expr.offset,Mono.weight,Bool.false_eq_true,if_false,List.all_nil,if_true,
      mul_one,Nat.zero_add,neg,c] at l
    norm_num at l
    omega
  have totalPos : 0≤total (fun p : K×K => 7+e.value (mark T p)) :=
    sum_nonneg (fun u hu => sum_nonneg (fun v _ => each u v (mem_erase.mp hu).1))
  rw [total_add (fun _ : K×K => (7:ℤ)) (fun p => e.value (mark T p)),total_const,
    same_average T rep d e (model tag) valid modelValid balance,model_total,ZMod.card,sz] at totalPos
  norm_num at totalPos

#print axioms excludes_pages
end Erdos142PolyCertificate45
