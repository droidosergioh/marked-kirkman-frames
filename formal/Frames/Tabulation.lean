import Frames.TableBits

namespace Frames.Table
open Fintype
variable {n g : ℕ}

def roundNo (x : Slot (Fin n) (Fin g)) := x.1.val*g + x.2.val

def pointNo (x : Cell (Fin n) (Fin g)) := roundNo x.2 * 2 + x.1.toNat

theorem roundBound (x : Slot (Fin n) (Fin g)) : roundNo x < n*g := combine x.1.isLt x.2.isLt

theorem bitBound (b : Bool) : b.toNat < 2 := by cases b <;> decide

theorem pointBound (x : Cell (Fin n) (Fin g)) : pointNo x < n*(g*2) := by
  rw [← Nat.mul_assoc]
  exact combine (roundBound x.2) (bitBound x.1)

theorem roundGroup (x : Slot (Fin n) (Fin g)) : roundNo x / g = x.1.val := by
  have pos : 0 < g := Nat.zero_lt_of_lt x.2.isLt
  rw [roundNo,mul_comm x.1.val g,Nat.mul_add_div pos,Nat.div_eq_of_lt x.2.isLt,Nat.add_zero]

theorem pointHalf (x : Cell (Fin n) (Fin g)) : pointNo x / 2 = roundNo x.2 := by
  rw [pointNo,mul_comm (roundNo x.2),Nat.mul_add_div (by decide : 0<2),
    Nat.div_eq_of_lt (bitBound x.1),Nat.add_zero]

theorem pointGroup (x : Cell (Fin n) (Fin g)) : pointNo x / (g*2) = x.2.1.val := by
  rw [mul_comm g 2, ← Nat.div_div_eq_div_mul,pointHalf,roundGroup]

variable [NeZero n] [NeZero g]

def unpackR (n g : ℕ) [NeZero n] [NeZero g] (x : ℕ) : Slot (Fin n) (Fin g) :=
  (⟨x/g%n,Nat.mod_lt _ (NeZero.pos n)⟩,⟨x%g,Nat.mod_lt _ (NeZero.pos g)⟩)

def unpackP (n g : ℕ) [NeZero n] [NeZero g] (x : ℕ) : Cell (Fin n) (Fin g) :=
  (decide (x%2 = 1),unpackR n g (x/2))

theorem unpackRound (x : Slot (Fin n) (Fin g)) : unpackR n g (roundNo x) = x := by
  apply Prod.ext
  · apply Fin.ext
    change roundNo x / g % n = x.1.val
    rw [roundGroup,Nat.mod_eq_of_lt x.1.isLt]
  · apply Fin.ext
    change roundNo x % g = x.2.val
    rw [roundNo,Nat.mul_comm x.1.val g,Nat.mul_add_mod,Nat.mod_eq_of_lt x.2.isLt]

theorem unpackPoint (x : Cell (Fin n) (Fin g)) : unpackP n g (pointNo x) = x := by
  unfold unpackP
  rw [pointHalf,unpackRound,pointNo,Nat.mul_comm (roundNo x.2),Nat.mul_add_mod,
    Nat.mod_eq_of_lt (bitBound x.1)]
  rcases x with ⟨_|_,w⟩ <;> rfl

structure Data where
  r : ℕ
  a : ℕ
  b : ℕ
  c : ℕ

def vertex (n g : ℕ) [NeZero n] [NeZero g] (u i : ℕ) :=
  unpackP n g (word u (n*(g*2)) i)

def localMark (N : ℕ) (d : Data) (i : ℕ) :=
  decide (word d.a N i % 2 + word d.b N i % 2 + word d.c N i % 2 ≠ 1)

def good (n g k : ℕ) (d : Data) : Prop :=
  let N := n*(g*2)
  every (localMark N d) k = true ∧
  full n g (g*2) (edge N d.r d.a k ||| edge N d.r d.b k ||| edge N d.r d.c k) ∧
  full n (g*2) (g*2) (edge N d.a d.b k ||| edge N d.b d.a k ||| edge N d.a d.c k |||
    edge N d.c d.a k ||| edge N d.b d.c k ||| edge N d.c d.b k)

instance (n g k : ℕ) (d : Data) : Decidable (good n g k d) := by
  unfold good
  dsimp only
  infer_instance

omit [NeZero n] [NeZero g] in
theorem marked {a b c : Cell (Fin n) (Fin g)}
    (h : a.1.toNat + b.1.toNat + c.1.toNat ≠ 1) :
    MarkedTriple (fun v => v.1 = false) (tri a b c) := by
  rintro i j k ne hi hj
  fin_cases i <;> fin_cases j <;> simp [tri] at ne hi hj
  all_goals
    simp [hi,hj] at h
    fin_cases k <;> simp [tri,hi,hj,h]

theorem bit_eq (u i : ℕ) :
    (vertex n g u i).1.toNat = word u (n*(g*2)) i % 2 := by
  change (decide (word u (n*(g*2)) i % 2 = 1)).toNat = _
  have := Nat.mod_lt (word u (n*(g*2)) i) (by decide : 0 < 2)
  generalize word u (n*(g*2)) i % 2 = r at *
  interval_cases r <;> rfl

theorem pointHit {u v k : ℕ} (x : Slot (Fin n) (Fin g)) (y : Cell (Fin n) (Fin g))
    (h : (edge (n*(g*2)) u v k).testBit (roundNo x*(n*(g*2))+pointNo y) = true) :
    ∃ i : Fin k, unpackR n g ((u >>> (8*i.val))%256) = x ∧ vertex n g v i.val = y := by
  obtain ⟨i,hi,hj⟩ := edgeHit (pointBound y) h
  exact ⟨i,by rw [hi,unpackRound],by rw [vertex,hj,unpackPoint]⟩

theorem pairHit {u v k : ℕ} (x y : Cell (Fin n) (Fin g))
    (h : (edge (n*(g*2)) u v k).testBit (pointNo x*(n*(g*2))+pointNo y) = true) :
    ∃ i : Fin k, vertex n g u i.val = x ∧ vertex n g v i.val = y := by
  obtain ⟨i,hi,hj⟩ := edgeHit (pointBound y) h
  exact ⟨i,by rw [vertex,word,hi,Nat.mod_eq_of_lt (pointBound x),unpackPoint],
    by rw [vertex,hj,unpackPoint]⟩

def toPlan {k : ℕ} {d : Data} (h : good n g k d)
    (sz : k*3+2*g^2*n = 2*g^2*n^2) : Plan (Fin n) (Fin g) where
  B := Fin k
  r i := unpackR n g ((d.r >>> (8*i.val))%256)
  p i := tri (vertex n g d.a i) (vertex n g d.b i) (vertex n g d.c i)
  num := by simpa only [card_fin] using sz
  mark := by
    intro i
    apply marked
    rw [bit_eq,bit_eq,bit_eq]
    exact of_decide_eq_true (everyGet h.1 i)
  points := by
    intro x y ne
    have hh := off (NeZero.pos g) (NeZero.pos (g*2)) h.2.1 (roundBound x) (pointBound y)
      (by rw [roundGroup,pointGroup]; exact fun he => ne (Fin.ext he))
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with (a|b)|c
    · obtain ⟨i,h1,h2⟩ := pointHit x y a
      exact ⟨i,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pointHit x y b
      exact ⟨i,1,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pointHit x y c
      exact ⟨i,2,h1,h2⟩
  pairs := by
    intro x y ne
    have hh := off (NeZero.pos (g*2)) (NeZero.pos (g*2)) h.2.2 (pointBound x) (pointBound y)
      (by rw [pointGroup,pointGroup]; exact fun he => ne (Fin.ext he))
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with ((((a|b)|c)|d)|e)|f
    · obtain ⟨i,h1,h2⟩ := pairHit x y a
      exact ⟨i,0,1,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pairHit x y b
      exact ⟨i,1,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pairHit x y c
      exact ⟨i,0,2,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pairHit x y d
      exact ⟨i,2,0,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pairHit x y e
      exact ⟨i,1,2,h1,h2⟩
    · obtain ⟨i,h1,h2⟩ := pairHit x y f
      exact ⟨i,2,1,h1,h2⟩

end Frames.Table
