module

public import GSH.Fixture.Inventory

@[expose] public section

set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces Terminal
variable {A M V J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
    {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {L : Orbit.Lamp A} {a : Orbit.Factors L} {clock : Clock D a}
    {C : Equipment S D L.Q} {π : CountClock.Plan J H S.tag}
    {d z reach Ys width margin x y m : Int}

/-- The early arithmetic is complete at this point except for
the single-age recovery scale. In particular the angular board
may already be compiled over its relative input alphabet. -/
structure Line (C : Equipment S D L.Q) (a : Orbit.Factors L) where
  early : Terminal.Early L C
  B : Int
  h : Int
  number : Pilot.Common a early.d K.τ early.num
  period : Pilot.Basis (B:=S.B) early.reg early.step B
  shape : early.step=h*S.F.N+1
  pos : 0<h
  spine : S.F.N≤early.reach ∧ early.reach+S.F.N≤early.d
  broad : early.d≤early.Ys
  tower : 1000*early.Ys<early.step
  gap : 10*G.D<L.Q
  setup : L.Q≤G.pad
  budget : Circuit.Budget G L n

theorem line (C : Equipment S D L.Q) (a : Orbit.Factors L)
    (gap : 10*G.D<L.Q) (pad : L.Q≤G.pad) (budget : Circuit.Budget G L n)
    (lo : S.F.N≤reach) (hi : reach+S.F.N≤d) (large : d≤Ys) (limit : Int) :
    ∃ e : Line C a, e.early.d=d ∧ e.early.reach=reach ∧
      e.early.Ys=Ys ∧ limit<e.h ∧ limit<e.early.step := by
  have pos : 0<S.F.N := S.F.toFrame.positive
  obtain ⟨num,j⟩ := Pilot.common a d G.tp
  obtain ⟨r⟩ := Pilot.registry S.F.tags j.positive S.F.N
  obtain ⟨h,hh,p,l,u,div⟩ := Pilot.step_size S.F.N pos j.positive (max limit (1000*Ys))
  obtain ⟨B,base,_⟩ := Pilot.basis (B:=S.B) r j (by omega) u div
  let e : Terminal.Early L C := ⟨num,reach,h*S.F.N+1,Ys,r,d⟩
  exact ⟨⟨e,B,h,j,base,rfl,p,⟨lo,hi⟩,large,Int.lt_of_le_of_lt (Int.le_max_right ..) l,
    gap,pad,budget⟩,rfl,rfl,rfl,Int.lt_of_le_of_lt (Int.le_max_left ..) hh,
    Int.lt_of_le_of_lt (Int.le_max_left ..) l⟩

namespace Line
variable (e : Line C a)

theorem large : S.F.N≤e.early.d := by
  have := e.spine
  have : 0<S.F.N := S.F.toFrame.positive
  omega

theorem positive : 0<e.early.d := Int.lt_of_lt_of_le S.F.toFrame.positive e.large

theorem base (clock : Clock D a) : U.total∣e.B := by
  -- A calibrated Clock supplies the match to the external pilot order.
  apply Int.dvd_trans _ e.period.factor
  apply Int.dvd_trans _ (Int.dvd_mul_left ..)
  exact Int.dvd_trans (first clock) e.number.small

theorem stage : e.early.horizon∣e.B := Int.dvd_trans (Int.dvd_mul_right ..) e.period.factor

theorem turns : K.τ∣e.B := by
  have u := e.number.all 1 (by decide) e.positive
  rw [Int.one_mul] at u
  exact Int.dvd_trans u (Int.dvd_trans (Int.dvd_mul_left ..) e.period.factor)

end Line
end
end GSH.Fixture

