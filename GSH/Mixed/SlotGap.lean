module

public import GSH.Mixed.Canonical
public import GSH.Service.Closed

@[expose] public section

/-!
Coding a low issue at the gap before its actual closing
symbol instead of inside the long void preserves both
the visit block and the relative order against every visit.
It also leaves room for a terminal operation on that symbol.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {s₀ b : Nat}
  {D₀ : GSH.Beacon.Ports U s₀} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}



theorem ActiveFrame.canonical {t u v : Tape α M D d} {f : Frame α M D d}
    (h : ActiveFrame L t u f v) :
    index t (endAt u f)<t.length := by
  have e : t=(u++[f.opening]++Tape.plain f.writing)++f.closing::v := by
    rw [h.full,List.append_assoc,List.append_assoc]
    rfl
  have k : headAt (u++[f.opening]++Tape.plain f.writing)=endAt u f := by
    rw [head_advance,head_advance]
    rw [show headAt [f.opening]=0 from rfl,Nat.add_zero,endAt]
    unfold headAt
    rw [letters_plain]
  rw [e,index_first (Nat.le_of_eq k.symm),List.length_append,List.length_cons]
  have := index_le (u++[f.opening]++Tape.plain f.writing) (endAt u f)
  omega

namespace PortRef
variable {t : Incidence.Program α M V D₀ b Aux d}
  {a : PortRef α M V D₀ b Aux d}

theorem Known.canonical (h : a.Known L t) : index t a.output<t.length := by
  obtain ⟨u,f,v,k,_,e,_⟩ := h
  rw [←e]
  exact k.canonical

end PortRef

namespace PortRef
variable {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w : Journal α M (Record D₀ M V b Aux) g.d}
  {a : PortRef α M V D₀ b Aux g.d} {i j : Nat}

def atSlot (s : GSH.Sites.Scale) (a : PortRef α M V D₀ b Aux d) := a.output-100*s.δ

theorem Known.void (h : a.Known L (Journal.erase w))
    (ok : Almanac.permitted L w)
    (lo : atSlot s a≤i) (hi : i≤a.output) :
    ¬ (F.changed w).site i := by
  obtain ⟨u,f,v,k,_,e,_⟩ := Spot.installed (A:=F.actual _ ok) h
  unfold atSlot at lo
  rw [←e] at lo hi
  have low : Geom.slot s u f≤i := lo
  exact k.void (Nat.le_trans (Nat.le_of_lt k.slot_before.1) low)
    (Nat.lt_of_le_of_lt hi k.slot_before.2.2)

theorem Known.distinct (h : a.Known L (Journal.erase w))
    (ok : Almanac.permitted L w)
    (attend : Attend (F.changed w) i) :
    i<atSlot s a ∨ a.output<i := by
  by_cases r : i<atSlot s a
  · exact .inl r
  exact .inr (Nat.lt_of_not_ge fun le =>
    h.void (F:=F) ok (Nat.le_of_not_gt r) le attend.alive.2)

theorem Known.label (F : Almanac T R s C L (Record D₀ M V b Aux))
    (h : a.Known L (Journal.erase w)) (ok : Almanac.permitted L w) :
    block (F.changed w) (atSlot s a)=block (F.changed w) a.output := by
  let Q := F.changed w
  let n := block Q (atSlot s a)
  apply Nat.le_antisymm (Q.label_mono (Nat.sub_le _ _)) (Nat.le_of_not_gt _)
  intro e
  have key := (Q.lt_label (f:=Q.pick 0) (x:=a.output) (i:=n)).mp e
  have visit : Attend Q (Q.chart.step (Q.pick 0) n) := ⟨key.2,n,rfl⟩
  rcases h.distinct (F:=F) ok visit with l|r
  · have b := (Q.lt_label (f:=Q.pick 0) (x:=atSlot s a) (i:=n)).mpr ⟨Nat.le_of_lt l,key.2⟩
    exact Nat.lt_irrefl _ b
  exact Nat.not_lt_of_ge key.1 r

theorem Known.by_visit (h : a.Known L (Journal.erase w))
    (ok : Almanac.permitted L w) (attend : Attend (F.changed w) i) :
    a.output<i ↔ atSlot s a<i := by
  have y : atSlot s a≤a.output := Nat.sub_le _ _
  rcases h.distinct (F:=F) ok attend <;> omega

theorem Known.large (w : Wide s d L)
    {x : PortRef α M V D₀ b Aux d}
    {t : Incidence.Program α M V D₀ b Aux d} (h : x.Known L t) :
    x.input+100*s.δ≤x.output ∧ 0<x.output ∧ atSlot s x+100*s.δ=x.output := by
  unfold atSlot
  have := h.long
  have := w.long
  have := w.facts
  omega

end PortRef
end
end GSH.Mixed.Cold
