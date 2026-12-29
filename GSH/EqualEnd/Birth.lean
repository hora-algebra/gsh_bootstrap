module

public import GSH.EqualEnd.Seal

@[expose] public section

/-! Complete restart interface. The segment generator, initial
waiting claims, exact surviving partner and translated future
proposal share a single actual template. -/
set_option autoImplicit false
namespace GSH.Fixture
noncomputable section
open Classical Mixed Mixed.PacketSpec Mixed.Cold
namespace EqualEnd
open Cove

open Geom Avoider Incidence
variable {A M V Aux : Type} {p : Param} {U : Beacon.Tables p} {n b d L : Nat}
    {D : Beacon.Ports U n} {T : Action A M V}

open Geom.Tape
open GSH.Dispatch GSH.Recall
variable {g : RawScale} {s : GSH.Sites.Scale} {R : Raw A g} {C : Code A M}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {E I : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}
    {u v x t y t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}

variable {B : Ledger F} {J : Dispatching F}


structure Birth (F : Almanac T R s C L (Record D M V b Aux))
    (t u v : Incidence.Program A M V D b Aux g.d)
    (f : Frame A M (Record D M V b Aux) g.d) : Prop where
  old : ActiveFrame L t u f v
  wf : WellFormed L v
  left : f.kind.left
  no : f.kind.right=false

namespace Birth

theorem from_actual (F : Almanac T R s C L (Record D M V b Aux))
    (wf : WellFormed L t) (yes : ActiveFrame L t u f v)
    (left : f.kind.left) (no : f.kind.right=false) : Birth F t u v f := by
  obtain ⟨out⟩ := (finish_here yes.text).display wf
  exact ⟨yes,out.suffix_ok,left,no⟩

variable (r : Birth F t u v f)
include r

theorem owner (own : (name u f).Own c L t) :
    let z := restart T L f
    let w := play T L f v
    (c=name u f ∧ z.Own z L w) ∨
      ∃ c', z.Mate c' L w ∧ c'.data=c.data ∧
      (name u f).output+c'.input=z.output+c.input ∧
      (name u f).output+c'.output=z.output+c.output := by
  have big : 3*g.d<L := by have := F.space.facts;omega
  rcases new_own (T:=T) big r.wf r.old r.left r.no own with ⟨_,eq,yes⟩ | pair
  · exact .inl ⟨eq,.inl ⟨yes,rfl⟩⟩
  exact .inr pair

theorem single (solo : (name u f).Alone L t) :
    (restart T L f).Alone L (play T L f v) := by
  have ok : ActiveFrame L t u f ((cutSeal v).1++(cutSeal v).2) := by
    rw [combined];exact r.old
  exact lone_left F.length_pos ok (new_frame r.old.valid) (new_match r.left r.no) r.left solo

theorem clear (J : Dispatching F) (B : Ledger F) :
    let initial := (template f).script T L
    Dossier.Waiting J B initial (cutSeal v).1 (FirstSite.empty A M V D b Aux g.d) initial :=
  FirstSite.new_waiting r.wf r.old.valid

theorem paid (S : Station K P) (reg : Pilot.Registry I num S.F.N) (step : Int)
    (onto : Onto T) : F.debit S reg step (play T L f v) (restart T L f).output=T.zero :=
  new_debit F S reg step onto r.old.valid

theorem received (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o)
    (toSeal : F.uFirst S t (name u f).output≤(name u f).output+headAt (cutSeal v).1) :
    let z := restart T L f
    Receipt F S (play T L f v) z o ∧
      F.uFirst S t (name u f).output+z.output=
        F.uFirst S (play T L f v) z.output+(name u f).output :=
  retained last fin e r.old r.wf toSeal

end Birth
end EqualEnd
end
end GSH.Fixture

