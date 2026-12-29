module

public import GSH.EqualEnd.Pass

@[expose] public section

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
    {u v x t y r t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}

abbrev full (T : Action A M V) (L : Nat) (f : Frame A M (Record D M V b Aux) g.d)
    (v : Incidence.Program A M V D b Aux g.d) := (template f).script T L++v


theorem margin (T : Action A M V) (ok : f.Admissible L) :
    let z := restart T L f
    (z.input:Int)<z.saved.atU z.right := by
  intro z
  have seq : z.input+L+b<z.output := by
    have q : L+b+1≤(L+b+1)*f.q.val := Nat.le_mul_of_pos_right _ ok.positive
    change 0+L+b<headAt ([] : Incidence.Program A M V D b Aux g.d)+(renew T L f).writing.length
    rw [Frame.writing_length]
    change 0+L+b<0+(L+b+1)*f.q.val
    omega
  have low := (PortData.range z.data).1
  rw [z.representative]
  omega

theorem softened (T : Action A M V) (yes : ActiveFrame L t u f v)
    (no : f.kind.right=false) (wf : WellFormed L v) :
    Matched L t (full T L f v) u [] v f (renew T L f) := by
  refine ⟨yes,⟨rfl,(by intro h; cases h),(template f).admissible T L (proper yes.valid)⟩,
    wf,rfl,rfl,?_⟩
  show (_ ∧ _) ↔ (false=true ∧ false=false)
  simp [no]

theorem shift (m : West a z) :
    a.saved.atU a.right+z.output=z.saved.atU z.right+a.output := by
  rw [Record.atU,Record.atU,m.y,PortRef.right,PortRef.right,m.trim]
  omega

theorem issued (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o) (yes : ActiveFrame L t u f v) (wf : WellFormed L v) :
    let z := restart T L f
    Receipt F S (full T L f v) z o ∧
      F.uFirst S t (name u f).output+z.output=
        F.uFirst S (full T L f v) z.output+(name u f).output := by
  intro z
  have m := softened T yes e.used.2.1 wf
  have w : West (name u f) z := new_match e.used.1 e.used.2.1
  let i := (name u f).saved.atU (name u f).right
  let j := z.saved.atU z.right
  have a : (headAt u:Int)<i := e.margin
  have b : (z.input:Int)<j := margin T yes.valid
  have c : i+z.output=j+(name u f).output := shift w
  have d : i.toNat+z.output=j.toNat+(name u f).output := by omega
  have x : i=(i.toNat:Int) := by omega
  have y : j=(j.toNat:Int) := by omega
  have right : WellFormed L (full T L f v) :=
    ((template f).legal T L (proper yes.valid)).1.1.append wf
  have pair := m.suffix last fin (present yes e.ready) e.ready.1 right d
    (by omega) (Nat.zero_le _) (e.past x)
  have seen : z.Known L (full T L f v) :=
    known m.second.active m.second.valid m.second.text
  obtain ⟨ok,first⟩ := e.transfer w seen b x y pair
  exact ⟨ok,by omega⟩

end EqualEnd
end
end GSH.Fixture

