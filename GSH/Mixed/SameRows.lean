module

public import GSH.Mixed.Passage

@[expose] public section

/-!
Separating the comparison against already completed issues from
tests on the suffix. Weak challenges can straddle the cut. These
are discharged separately by the choice of the checkpoint.
-/
set_option autoImplicit false
namespace GSH.Mixed.Hot.Booklet
open GSH.Pay GSH.Control GSH.Beacon PacketSpec
open scoped Classical
noncomputable section

variable {K Y V : Type} {p : Param} {A : FrameTimes} {T : Beacon.Tables p}
    {B C : Booklet p K Y V} {i j x m n : Nat}


def Before (B : Booklet p K Y V) (A : FrameTimes) (T : Beacon.Tables p) (i : Nat) :=
  ∀ j, (B.notice j).present → ¬B.PastRefusal A T i j

def Rest (B : Booklet p K Y V) (A : FrameTimes) (T : Beacon.Tables p) (i : Nat) :=
  (B.episode A T).Qualified i ∧
  ∀ j, (B.notice j).present → ¬B.WeakRefusal A i j ∧ ¬B.FutureRefusal A T i j

theorem separate (a : (B.notice i).present) :
    (B.episode A T).Wins i ↔ B.Before A T i ∧ B.Rest A T i := by
  rw [Episode.outcome]
  constructor
  · rintro ⟨q,no⟩
    refine ⟨fun j e bad => no ⟨j,(B.challenge A T a).mpr ⟨e,.inl bad⟩⟩,q,?_⟩
    intro j e
    exact ⟨fun bad => no ⟨j,(B.challenge A T a).mpr ⟨e,.inr (.inl bad)⟩⟩,
      fun bad => no ⟨j,(B.challenge A T a).mpr ⟨e,.inr (.inr bad)⟩⟩⟩

  rintro ⟨past,q,f⟩
  refine ⟨q,?_⟩
  rintro ⟨j,e⟩
  obtain ⟨p,r|w|y⟩ := (B.challenge A T a).mp e
  · exact past j p r
  · exact (f j p).1 w
  exact (f j p).2 y

structure Match (B C : Booklet p K Y V) (x : Nat) : Prop where
  size : B.size=x+C.size
  notice : ∀ i, 0<i →
    B.notice (x+i)= {C.notice i with last:=x+(C.notice i).last}
  time : ∀ i, 0<i →
    B.clock (x+i)+C.clock 1=C.clock i+B.clock (x+1)

structure SameGoal (B C : Booklet p K Y V) (x i : Nat) : Prop where
  pos : (B.request (x+i)).pos=x+(C.request i).pos
  terminal : (B.request (x+i)).terminal=(C.request i).terminal
  general : (B.request (x+i)).general=(C.request i).general

namespace Match
variable (a : Match B C x)
include a

theorem front (h : 0<i) : B.kind (x+i)=C.kind i := by
  rw [kind,ite_eq_right (by omega),kind,ite_eq_right (Nat.ne_of_gt h),a.notice i h]

theorem last_entry (h : 0<i) :
    (B.notice (x+i)).last=x+(C.notice i).last := by rw [a.notice _ h]

omit a in
theorem room (h : 0<i) : 0<(C.notice i).last := Nat.lt_of_lt_of_le h (C.forward _)

theorem visible (h : 0<i) : (B.notice (x+i)).present ↔ (C.notice i).present := by
  rw [a.notice _ h]

theorem equal (h : 0<i) (k : 0<j) :
    B.clock (x+i)=B.clock (x+j) ↔ C.clock i=C.clock j := by
  have := a.time i h
  have := a.time j k
  omega

theorem late (h : 0<i) (k : 0<j) (n : Nat) :
    B.clock (x+i)≤B.clock (x+j)+n ↔ C.clock i≤C.clock j+n := by
  have := a.time i h
  have := a.time j k
  omega

theorem early (h : 0<i) (k : 0<j) (n : Nat) :
    B.clock (x+i)+n≤B.clock (x+j) ↔ C.clock i+n≤C.clock j := by
  have := a.time i h
  have := a.time j k
  omega

theorem timing (h : 0<i) (g : SameGoal B C x i) :
    (B.episode A T).Timely (x+i) ↔ (C.episode A T).Timely i := by
  rw [B.precise,C.precise,g.pos,a.last_entry h,a.size,a.front h,g.terminal,
    Nat.add_assoc,Nat.add_assoc,a.early h (Nat.succ_pos _),a.late (Nat.succ_pos _) h,
    Nat.add_le_add_iff_left,Nat.add_le_add_iff_left]

theorem ready (h : 0<i) (g : SameGoal B C x i) :
    (B.episode A T).Qualified (x+i) ↔ (C.episode A T).Qualified i := by
  rw [Episode.Qualified,Episode.Qualified,a.timing h g]
  change (_ ∧ (B.kind _=_ → (B.request _).terminal=_ → (B.notice _).weak)) ↔ _
  rw [g.terminal,a.front h,a.notice _ h];rfl

end Match
end
end GSH.Mixed.Hot.Booklet
