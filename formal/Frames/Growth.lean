import Frames.FourColumns
import Frames.Induction

/-! A uniform closure argument starting from the interval 4 through 23. -/
namespace Frames
open Fintype
namespace Growth
variable {g q r s : ℕ}

theorem extend (d : Grid (Fin q)) (hr : r ≤ q) (hs : s ≤ q)
    (tiny : ∀ t, 4 ≤ t → t ≤ 6 → Family g t)
    (fq : Family g (q+1)) (fr : Family g (r+1)) (fs : Family g (s+1)) :
    Family g (4*q+r+s+1) := by
  open Truncate in
    have grow := (master d hr hs).width (m:=1) (g:=g)
    simp only [one_mul,cardinal] at grow
    apply grow
    · intro t
      obtain ⟨lo,hi⟩ := between d t r s
      exact tiny _ lo hi
    · intro z
      rw [show card (A q r s z) = Truncate.size q r s z from card_fin _]
      have t : Truncate.size q r s z = q ∨ Truncate.size q r s z = r ∨
          Truncate.size q r s z = s := by
        unfold Truncate.size
        split_ifs <;> simp
      rcases t with e|e|e <;> rw [e] <;> assumption

theorem choose (k : ℕ) (lo : 23 ≤ k) :
    ∃ q : ℕ, 5 ≤ q ∧ (q = 9 ∨ q%6 = 1 ∨ q%6 = 5) ∧ 4*q+3 ≤ k ∧ k ≤ 6*q := by
  by_cases a : k ≤ 30
  · exact ⟨5,by decide,by decide,lo,by omega⟩
  by_cases b : k ≤ 42
  · exact ⟨7,by decide,by decide,by omega,by omega⟩
  by_cases c : k ≤ 54
  · exact ⟨9,by decide,by decide,by omega,by omega⟩
  let m := (k-3)/4
  by_cases e : m%6 = 0
  · exact ⟨m-1,by omega,by omega,by omega,by omega⟩
  by_cases f : m%6 = 5
  · exact ⟨m,by omega,by omega,by omega,by omega⟩
  exact ⟨m/6*6+1,by omega,by omega,by omega,by omega⟩

theorem split (k q : ℕ) (lo : 5 ≤ q) (h1 : 4*q+3 ≤ k) (h2 : k ≤ 6*q) :
    ∃ r s, k = 4*q+r+s ∧ 3 ≤ r ∧ r ≤ q ∧ (s = 0 ∨ 3 ≤ s) ∧ s ≤ q := by
  by_cases a : k ≤ 5*q
  · exact ⟨k-4*q,0,by omega,by omega,by omega,by omega,by omega⟩
  by_cases b : k ≤ 5*q+3
  · exact ⟨k-4*q-3,3,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨q,k-5*q,by omega,by omega,by omega,by omega,by omega⟩

theorem all (small : ∀ t, 4 ≤ t → t ≤ 23 → Family g t) (n : ℕ) (hn : 4 ≤ n) :
    Family g n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases sm : n ≤ 23
    · exact small n hn sm
    obtain ⟨q,lo,ok,h1,h2⟩ := choose (n-1) (by omega)
    obtain ⟨r,s,eq,_,ur,ns,us⟩ := split (n-1) q lo h1 h2
    let _ : NeZero q := ⟨by omega⟩
    have fs : Family g (s+1) := by
      rcases ns with zero|_
      · subst s; exact ⟨Plan.empty (Fin 1) (Fin g)⟩
      exact ih _ (by omega) (by omega)
    rw [show n=4*q+r+s+1 by omega]
    exact extend (Grid.standard q ok) ur us (fun t l _ => small t l (by omega))
      (ih _ (by omega) (by omega)) (ih _ (by omega) (by omega)) fs

end Growth
end Frames
