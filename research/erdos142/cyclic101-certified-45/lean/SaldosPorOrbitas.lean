import MediaDePolinomiosAfins

/-! Collect consecutive signed coefficients with the same orbit label.
This sparse representation keeps kernel reduction independent of unused labels. -/
namespace Erdos142Polynomial
abbrev Ledger := List (ℕ×ℤ)
def entry (i : ℕ) : Ledger→ℤ
  | [] => 0
  | (j,v)::xs => (if i=j then v else 0)+entry i xs

def post (j : ℕ) (v : ℤ) : Ledger→Ledger
  | [] => [(j,v)]
  | (a,b)::xs => if j=a then (a,b+v)::xs else (j,v)::(a,b)::xs

def Expr.collect : Expr→Ledger→Ledger
  | .zero, xs => xs
  | .leaf m, xs => post m.tag m.weight xs
  | .plus l r, xs => r.collect (l.collect xs)

theorem entry_post (i j : ℕ) (v : ℤ) (xs : Ledger) :
    entry i (post j v xs)=entry i xs+(if i=j then v else 0) := by
  cases xs with
  | nil => simp [post,entry]
  | cons p xs =>
    obtain ⟨a,b⟩ := p
    by_cases eq : j=a
    · subst j; by_cases hit : i=a <;> simp [post,entry,hit] <;> ring
    · simp [post,entry,eq]; ring

theorem entry_collect (e : Expr) (xs : Ledger) (i : ℕ) :
    entry i (e.collect xs)=entry i xs+e.weightAt i := by
  induction e generalizing xs with
  | zero => simp [Expr.collect,Expr.weightAt]
  | leaf m => exact entry_post .. 
  | plus l r hl hr => simp [Expr.collect,Expr.weightAt,hr,hl,add_assoc]

def withoutZeros (xs : Ledger) : Ledger := xs.filter (fun p => p.2!=0)

theorem entry_withoutZeros (xs : Ledger) (i : ℕ) : entry i (withoutZeros xs)=entry i xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨j,v⟩ := p
    by_cases zero : v=0
    · subst v; simpa [withoutZeros,entry] using ih
    · simpa [withoutZeros,entry,zero] using congrArg ((if i=j then v else 0)+·) ih

theorem weights_of_entries (e f : Expr) (D : ℕ) (L M : Ledger)
    (hL : withoutZeros (e.collect [])=L) (hM : withoutZeros (f.collect [])=M)
    (agree : (List.range D).all (fun i => decide (entry i L=entry i M))=true) :
    ∀ i<D,e.weightAt i=f.weightAt i := by
  intro i hi
  have v := of_decide_eq_true (List.all_eq_true.mp agree i (List.mem_range.mpr hi))
  rw [←hL,←hM,entry_withoutZeros,entry_withoutZeros,entry_collect,entry_collect] at v
  simpa [entry] using v

#print axioms weights_of_entries
end Erdos142Polynomial
