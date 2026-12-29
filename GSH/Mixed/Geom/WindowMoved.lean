module

public import GSH.Mixed.Geom.WindowSoft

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
    {u v x t y t' : Incidence.Program A M V D b Aux g.d}
    {a z c : PortRef A M V D b Aux g.d}
    {f : Frame A M (Record D M V b Aux) g.d}

variable {r₀ : Incidence.Program A M V D b Aux g.d}
    {f' : Frame A M (Record D M V b Aux) g.d}
    {i j h h' : Nat}

variable {o : Dispatch.Out p M V}


open GSH.Settling
variable {q q' : Nat} {post : Option Nat}
namespace Birth
variable (r : Birth F t u v f)
include r




theorem reissue_cut (last : Boundary.AtLast F) (fin : F.Final)
    (e : Receipt F S t (name u f) o) (history : WellFormed L r₀)
    (solo : (name u f).Alone L t)
    (long : 121≤p.L.H)
    (table : WindowOffer F t (F.uFirst S t (name u f).output) q o post)
    (eq : q+(name r₀ f).output=q'+(name u f).output)
    (past : q≤(name u f).output+headAt (cutSeal v).1) :
    let z := name r₀ f
    let y := r₀++f.emit++(cutSeal v).1
    z.Alone L y ∧ Receipt F S y z o ∧ WindowOffer F y (F.uFirst S y z.output) q' o post := by
  intro z y
  obtain ⟨old,prices⟩ := r.reissue last fin e history (by omega) table eq
  have fit : SamePast (r₀++f.emit++v) y q' := by
    refine ⟨y,(cutSeal v).2,[],?_,(List.append_nil _).symm,?_⟩
    · unfold y
      rw [List.append_assoc (r₀++f.emit),combined]
    change q'≤headAt (r₀++f.emit++(cutSeal v).1)
    rw [head_advance,width_advance]
    omega
  have early := prices.later old.ready.1 (by omega)
  have valid : WellFormed L y := (history.append (.emit r.old.valid)).append r.wf.split.1
  obtain ⟨ready,same⟩ := closed fin old valid (fit.shorter (Nat.le_of_lt early))
  have ok : ActiveFrame L t u f ((cutSeal v).1++(cutSeal v).2) := by
    rw [combined];exact r.old
  refine ⟨lone_left F.length_pos ok ⟨rfl,r.old.active,r.old.valid⟩
    ⟨rfl,rfl,rfl,rfl⟩ r.left solo,ready,?_⟩
  rw [←same]
  exact prices.cut old.ready.1 valid fin long fit

end Birth
end EqualEnd
end
end GSH.Fixture
