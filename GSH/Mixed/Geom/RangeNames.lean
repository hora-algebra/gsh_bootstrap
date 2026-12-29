module

public import GSH.Mixed.Geom.RangeOffer

@[expose] public section

/-! General and on-orbit V names from the same checkpoint.
The old line is used even when it starts off the default orbit. -/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall GSH.Incidence GSH.Mixed.PacketSpec
open scoped Classical
noncomputable section

variable {α M V Aux : Type} {p : Param} {U : GSH.Beacon.Tables p} {n b L : Nat}
  {D : GSH.Beacon.Ports U n} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {F : Almanac T R s C L (Record D M V b Aux)}
  {t u v w l r : Incidence.Program α M V D b Aux g.d}
  {x y i j k q h₀ d i' j' : Nat}


variable {m j₀ i₀ q' : Nat}
  {name : VName p} {address : Line.Name}
  {π : Journal α M (Record D M V b Aux) g.d}

namespace Dossier
namespace VRange
variable (h : VRange F l w k q)
include h

theorem general (bounds : Ranks p s.δ s.g) (enough : 100*(m+3)+3000<p.L.d) :
    ∃ v : VName p, v.rank.isSome ∧ VAddress F l w k q m v := by
  have metric := F.measured _ h.wf
  obtain ⟨e,ok,lo,hi⟩ := metric.low h.live h.site (h.room enough) h.cap
  obtain ⟨low,high⟩ := ok.rank_bounds metric
  have slot := code_exact low (Nat.le_trans high bounds.target)
  have before := h.early (by omega)
  refine ⟨⟨⟨e.count,by omega⟩,some (PacketSpec.code p e.index)⟩,rfl,before,?_,?_,h.cap,?_⟩
  · exact Nat.le_trans (Nat.le_add_right ..) lo
  · exact Nat.le_trans (Nat.le_add_left ..) lo
  intro r same real
  have eq : q+headAt r=q-headAt l+headAt r+headAt l := by omega
  refine ⟨Nat.le_trans (Nat.le_add_right ..) lo,?_,same.few h.cap h.live eq⟩
  simp only [VName.goal,Pay.Goal.points,slot]
  exact ⟨real,same.named (address:=e) ok (by omega) eq⟩

theorem on_orbit (enough : 100*(m+3)+3000<p.L.d)
    (onPath : (F.line (l++w)).chart.step (headAt l+Tape.prospect s k w) i=q) :
    ∃ v : VName p, v.rank=none ∧ v.count.val=i ∧ VAddress F l w k q m v := by
  have far : (F.line (l++w)).clock s.δ (headAt l+Tape.prospect s k w)+
      100*((m+2)*s.δ) ≤ (F.line (l++w)).clock s.δ q := by
    have useful := h.room enough
    rw [Nat.add_mul (m+2) 1,Nat.one_mul] at useful
    omega
  have metric := F.measured _ h.wf
  obtain ⟨lo,hi⟩ := metric.low_orbit h.live far h.cap onPath
  have before := h.early (by omega)
  refine ⟨⟨⟨i,by omega⟩,none⟩,rfl,rfl,before,?_,?_,h.cap,?_⟩
  · exact Nat.le_trans (Nat.le_add_right ..) lo
  · exact Nat.le_trans (Nat.le_add_left ..) lo
  intro r same real
  have eq : q+headAt r=q-headAt l+headAt r+headAt l := by omega
  refine ⟨Nat.le_trans (Nat.le_add_right ..) lo,?_,same.few h.cap h.live eq⟩
  have f := same.steps (Nat.le_refl _) i
  rw [onPath] at f
  simp only [VName.goal,Pay.Goal.points]
  exact ⟨by change _<F.stop _;have := h.live;have := same.stop;omega,real,by omega⟩

theorem orbit (enough : 100*(m+3)+3000<p.L.d)
    (late : headAt l+Tape.prospect s k w<i) (before : i<q)
    (post : (F.line (l++w)).post i) (hit : (F.line (l++w)).chart.step i j=q) :
    ∃ v : VName p, v.rank=none ∧
      (F.line (l++w)).chart.step (headAt l+Tape.prospect s k w) v.count.val=q ∧
      VAddress F l w k q m v := by
  obtain ⟨z,e⟩ := (F.line (l++w)).chart.reaches
    ((F.line (l++w)).must (Nat.lt_trans before h.live) post) (Nat.le_of_lt late)
  have onPath : (F.line (l++w)).chart.step (headAt l+Tape.prospect s k w) (z+j)=q := by
    rw [Chart.step_add,e,hit]
  obtain ⟨v,empty,count,addr⟩ := h.on_orbit enough onPath
  exact ⟨v,empty,by rw [count];exact onPath,addr⟩

end VRange
end Dossier
end
end GSH.Mixed.Cold
