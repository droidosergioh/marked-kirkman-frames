import Frames.Orbit

/-! Turn the small orbit tables into uncompressed plans. -/
namespace Frames.Orbit
open Fintype
variable {q h g : ℕ}

def encode (x : Cell (I q h) (Fin g)) : E q h (g*2) :=
  (x.2.1, ⟨x.2.2.val*2+x.1.toNat,Table.combine x.2.2.isLt (Table.bitBound x.1)⟩)

def isOuter (n : ℕ) := decide (n%2 = 1)
variable [NeZero g]

def unpack (u : E q h (g*2)) : Cell (I q h) (Fin g) :=
  (isOuter u.2.val,u.1, ⟨u.2.val/2%g,Nat.mod_lt _ (NeZero.pos _)⟩)

theorem inverse (x : Cell (I q h) (Fin g)) : unpack (encode x) = x := by
  have div : (x.2.2.val*2+x.1.toNat)/2 = x.2.2.val := by
    have := Table.bitBound x.1
    omega
  have rem : (x.2.2.val*2+x.1.toNat)%2 = x.1.toNat := by
    have := Table.bitBound x.1
    omega
  simp only [unpack,encode,div,rem,isOuter,Nat.mod_eq_of_lt x.2.2.isLt]
  rcases x with ⟨_|_,i,j⟩ <;> rfl

variable [NeZero q]
abbrev Data := Table.Data

def point (q h g : ℕ) [NeZero g] (u i : ℕ) (z : ZMod q) :=
  unpack (g:=g) (move z (read q h (g*2) u i))

def localMark (q h g : ℕ) [NeZero g] (d : Data) (i : ℕ) :=
  decide ((point q h g d.a i 0).1.toNat + (point q h g d.b i 0).1.toNat +
    (point q h g d.c i 0).1.toNat ≠ 1)

def good (q h g k : ℕ) [NeZero g] (d : Data) : Prop :=
  let v := edges q h g (g*2) d.r
  let e := edges q h (g*2) (g*2)
  Table.every (localMark q h g d) k = true ∧
  full q h g (g*2) (v d.a k ||| v d.b k ||| v d.c k) ∧
  full q h (g*2) (g*2) (e d.a d.b k ||| e d.b d.a k ||| e d.a d.c k |||
    e d.c d.a k ||| e d.b d.c k ||| e d.c d.b k)

instance (q h g k : ℕ) [NeZero g] (d : Data) : Decidable (good q h g k d) := by
  unfold good
  dsimp only
  infer_instance

omit [NeZero q] [NeZero g] in
theorem marked {a b c : Cell (I q h) (Fin g)}
    (e : a.1.toNat + b.1.toNat + c.1.toNat ≠ 1) :
    MarkedTriple (fun v => v.1 = false) (tri a b c) := by
  rintro i j k ne hi hj
  fin_cases i <;> fin_cases j <;> simp [tri] at ne hi hj
  all_goals
    simp [hi,hj] at e
    fin_cases k <;> simp [tri,hi,hj,e]

variable [Subsingleton (Fin h)]

theorem pointHit {k u v : ℕ} (x : E q h g) (y : Cell (I q h) (Fin g)) (ne : x.1 ≠ y.2.1)
    (e : (edges q h g (g*2) u v k).testBit (code x (encode y)) = true) :
    ∃ i : Fin k, ∃ z, move z (read q h g u i.val) = x ∧ point q h g v i.val z = y := by
  obtain ⟨i,z,hx,hy⟩ := hit x (encode y) ne e
  exact ⟨i,z,hx,by rw [point,hy,inverse]⟩

theorem pairHit {k u v : ℕ} (x y : Cell (I q h) (Fin g)) (ne : x.2.1 ≠ y.2.1)
    (e : (edges q h (g*2) (g*2) u v k).testBit (code (encode x) (encode y)) = true) :
    ∃ i : Fin k, ∃ z, point q h g u i.val z = x ∧ point q h g v i.val z = y := by
  obtain ⟨i,z,hx,hy⟩ := hit (encode x) (encode y) ne e
  exact ⟨i,z,by rw [point,hx,inverse],by rw [point,hy,inverse]⟩

def toPlan {k : ℕ} {d : Data} (ok : good q h g k d)
    (sz : k*q*3+2*g^2*(q+h) = 2*g^2*(q+h)^2) : Plan (I q h) (Fin g) where
  B := Fin k × ZMod q
  r i := move i.2 (read q h g d.r i.1.val)
  p i := tri (point q h g d.a i.1.val i.2) (point q h g d.b i.1.val i.2)
    (point q h g d.c i.1.val i.2)
  num := by simpa only [I,card_prod,card_sum,card_fin,ZMod.card] using sz
  mark := by
    intro i
    apply marked
    exact of_decide_eq_true (Table.everyGet ok.1 i.1)
  points := by
    intro x y ne
    have hh := bit x (encode y) ne ok.2.1
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with (a|b)|c
    · obtain ⟨i,z,h1,h2⟩ := pointHit x y ne a
      exact ⟨(i,z),0,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pointHit x y ne b
      exact ⟨(i,z),1,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pointHit x y ne c
      exact ⟨(i,z),2,h1,h2⟩
  pairs := by
    intro x y ne
    have hh := bit (encode x) (encode y) ne ok.2.2
    simp only [Nat.testBit_or,Bool.or_eq_true] at hh
    rcases hh with ((((a|b)|c)|d)|e)|f
    · obtain ⟨i,z,h1,h2⟩ := pairHit x y ne a
      exact ⟨(i,z),0,1,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pairHit x y ne b
      exact ⟨(i,z),1,0,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pairHit x y ne c
      exact ⟨(i,z),0,2,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pairHit x y ne d
      exact ⟨(i,z),2,0,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pairHit x y ne e
      exact ⟨(i,z),1,2,h1,h2⟩
    · obtain ⟨i,z,h1,h2⟩ := pairHit x y ne f
      exact ⟨(i,z),2,1,h1,h2⟩

theorem certify {k : ℕ} {d : Data} (ok : good q h g k d)
    (sz : k*q*3+2*g^2*(q+h) = 2*g^2*(q+h)^2) : Family g (q+h) :=
  (toPlan ok sz).asFamily (card_fin g) (by simp [I,ZMod.card])

end Frames.Orbit
