import VarreduraDeLacunas

namespace Erdos142HoleScan

theorem no_space {k n x last t mask s : ℕ} (bound : ¬ (n-last)/k ≤ t) :
    search k n (rows k x (s+1)) x last t mask = false := by simp [rows,search,bound]

theorem no_step {k n x last t mask s : ℕ}
    (keep : (demands k x).all (fun e => (e &&& mask) != 0) = true →
      search k n (rows k (x+1) s) (x+1) last t mask = false)
    (skipSite : 0 < t → search k n (rows k (x+1) s) (x+1) x (t-1) (mask ||| 2^x) = false) :
    search k n (rows k x (s+1)) x last t mask = false := by
  rw [rows,search]
  cases h : (demands k x).all (fun e => (e &&& mask) != 0) <;> by_cases b : 0 < t <;> simp_all

end Erdos142HoleScan
