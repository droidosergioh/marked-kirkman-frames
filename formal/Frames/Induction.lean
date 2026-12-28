import Frames.Truncate

namespace Frames

theorem chooseQ (k : ℕ) (lo : 22 ≤ k) :
    ∃ q : ℕ, 5 ≤ q ∧ (q = 9 ∨ q%6 = 1 ∨ q%6 = 5) ∧ 4*q+2 ≤ k ∧ k ≤ 6*q := by
  by_cases a : k ≤ 30
  · exact ⟨5,by decide,by decide,lo,by omega⟩
  by_cases b : k ≤ 42
  · exact ⟨7,by decide,by decide,by omega,by omega⟩
  by_cases c : k ≤ 54
  · exact ⟨9,by decide,by decide,by omega,by omega⟩
  let m := (k-2)/4
  by_cases e : m%6 = 0
  · exact ⟨m-1,by omega,by omega,by omega,by omega⟩
  by_cases f : m%6 = 5
  · exact ⟨m,by omega,by omega,by omega,by omega⟩
  exact ⟨m/6*6+1,by omega,by omega,by omega,by omega⟩

theorem splitSize (k q : ℕ) (lo : 5 ≤ q) (h1 : 4*q+2 ≤ k) (h2 : k ≤ 6*q) :
    ∃ r s, k = 4*q+r+s ∧ 2 ≤ r ∧ r ≤ q ∧ s ≠ 1 ∧ s ≤ q := by
  by_cases a : k ≤ 5*q
  · exact ⟨k-4*q,0,by omega,by omega,by omega,by omega,by omega⟩
  by_cases b : k = 5*q+1
  · exact ⟨q-1,2,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨q,k-5*q,by omega,by omega,by omega,by omega,by omega⟩

/-- All odd group counts at least five, plus the empty one-group filling. -/
theorem plans (basis : ∀ i, 2 ≤ i → i ≤ 21 → F3 (2*i+1)) (k : ℕ) (h : k ≠ 1) : F3 (2*k+1) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases zero : k = 0
    · subst k
      exact ⟨Plan.empty (Fin 1) J⟩
    by_cases small : k ≤ 21
    · exact basis k (by omega) small
    obtain ⟨q,lo,ok,h1,h2⟩ := chooseQ k (by omega)
    obtain ⟨r,s,eq,lr,ur,ns,us⟩ := splitSize k q lo h1 h2
    let _ : NeZero q := ⟨by omega⟩
    rw [eq]
    exact Truncate.build (Grid.standard q ok) ur us
      (ih q (by omega) (by omega)) (ih r (by omega) (by omega)) (ih s (by omega) ns)

theorem oddPlans (basis : ∀ i, 2 ≤ i → i ≤ 21 → F3 (2*i+1)) (n : ℕ) (hn : 5 ≤ n) (odd : n%2 = 1) : F3 n := by
  have h := plans basis (n/2) (by omega)
  rwa [show 2*(n/2)+1 = n by omega] at h

end Frames
