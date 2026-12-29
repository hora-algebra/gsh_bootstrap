module

public import GSH.Mixed.Geom.WindowShift
public import GSH.Mixed.Geom.ThresholdRoom

@[expose] public section

/-! At the first actual counting visit after a U announcement
we use precisely the visible rank of the unchanged table. -/
set_option autoImplicit false
namespace GSH.Settling
open Mixed Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {a a' c c' z z' : PortRef α M V D b Aux g.d}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}

open GSH.Dispatch
variable {E : Type} {K : Dispatch.Service T p}
    {P : Pinning.Config E K.n K.τ}
    {S : Station K P} {I : Type} {num step : Int}
    {reg : Pilot.Registry I num S.F.N}

open Journal
variable {π π' : Journal α M (Record D M V b Aux) g.d}
variable {ahead : Out p M V} {post : Option Nat}


theorem WindowOffer.registered
    (h : WindowOffer F (erase π) (F.uFirst S (erase π) i) q ahead post)
    (ready : F.uReady S (erase π) i)
    (pending : Pending π x) (early : x≤i) (long : 41≤p.L.H) :
    ∃ j rank, F.uTimely S π i j ∧ j<q ∧
      F.uRank S (erase π) i j=some rank ∧
      (ahead.1.options rank).applies (F.line (erase π)) s.δ j q ∧
      Dossier.OnTarget post (ahead.1.options rank).goal := by
  have step := (F.line (erase π)).ordered s.δ (Nat.le_of_lt (F.u_strict S ready))
  have far : (F.line (erase π)).clock s.δ i+104*s.δ<(F.line (erase π)).clock s.δ q := by
    have := (F.measured _ ready.1).pos
    have := (h.charge ready.1).2
    have := Nat.mul_le_mul_right s.δ (show 21≤(p.L.H+1)/2 by omega)
    omega
  obtain ⟨j,timely,lt,_,cost⟩ := Almanac.u_present ready pending early far
  let a := F.uFirst S (erase π) i
  let Q := F.line (erase π)
  have shown : Q.Visible s.δ a j := by
    refine ⟨timely.1.2.2.1.alive.1,timely.1.2.2.1.alive.2,timely.bounds.2,?_⟩
    unfold Q a
    omega
  refine ⟨j,key p Q s.δ a j,timely,lt,?_,h.every j shown⟩
  exact rank_valid.mpr ⟨ready,shown,(key_value h.ranks (F.measured _ ready.1) shown).symm⟩

end
end GSH.Settling

