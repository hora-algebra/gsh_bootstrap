module

public import GSH.Service.Representative

@[expose] public section

/-! Genuine left-only uses. Even a closing mark at the
representative itself does not invalidate the tile test. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider Dispatch PacketSpec
open scoped Classical
noncomputable section
variable {A M V H Y E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g}
    {C : Code A M} {L : Nat}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
open Incidence
variable {U : Beacon.Tables p} {n b : Nat} {D : Beacon.Ports U n} {Aux : Type}
namespace Almanac
variable (F : Almanac T R s C L (Record D M V b Aux)) (S : Station K P)
    {t t' : Incidence.Program A M V D b Aux g.d} {i j a : Nat}
    {m : PortRef A M V D b Aux g.d}
variable {F S} {c h : Nat} {o : Dispatch.Out p M V}

theorem u_aim (yes : m.Known L t)
    (eq : m.saved.atU m.right=(h:Int))
    (data : F.uData S t m.output=some o)
    (later : m.output<F.aim t h o.2)
    (live : F.aim t h o.2<(F.line t).bound) :
    F.uFirst S t m.output=F.aim t h o.2 := by
  have w : m.output+F.uSkip S t m.output =
      max (m.output+1) (GSH.Sites.front s h (Dispatch.bit s o.2)) := by
    have z := m.representative
    rw [uSkip,uBit,data,displace_known yes F.length_pos]
    simp only [Option.map_some,Option.getD_some,extra,Dispatch.bit,GSH.Sites.front]
    split <;> omega
  rw [uFirst,w]
  have u : min (GSH.Sites.front s h (Dispatch.bit s o.2)) (F.line t).bound≤F.aim t h o.2 :=
    (GSH.Recall.search _ _ _).lower
  apply Nat.le_antisymm
  · exact (GSH.Recall.search _ _ _).least _ (by omega) live ((GSH.Recall.search _ _ _).yes live)
  · exact GSH.Recall.search_mono _ _ (Nat.le_max_right _ _)

theorem Represents.genuine (r : F.Represents m c h)
    (wf : Tape.WellFormed L t) (yes : m.Known L t) (ok : PortData.allowed m.data)
    (issued : East.read S (F.seam t c)=some o)
    (live : F.aim t c o.2<(F.line t).bound) :
    F.uData S t m.output=some o ∧ F.uFirst S t m.output=F.aim t c o.2 ∧
      F.uReady S t m.output := by
  obtain ⟨x,y⟩ := r.stable wf yes o.2
  have later := r.later wf yes live
  rw [y] at later live
  have a : min (GSH.Sites.front s h (Dispatch.bit s o.2)) (F.line t).bound≤F.aim t h o.2 :=
    (GSH.Recall.search _ _ _).lower
  have b := F.inside wf live
  unfold GSH.Sites.front at a
  have e := r.1
  have data : F.uData S t m.output=some o := by
    rw [F.data_known S yes ok (by omega) (by omega),e,Int.toNat_natCast,←x,issued]
  have first := u_aim yes e data later live
  exact ⟨data,first.trans y.symm,wf,by rw [data];simp,by rw [first];exact live⟩

end Almanac
end
end GSH.Mixed.Cold
