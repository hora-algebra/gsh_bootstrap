module

public import GSH.Mixed.Pressed

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape Avoider GSH.Recall
open scoped Classical
noncomputable section
variable {α β M D V : Type} {d L : Nat} {g : RawScale} {s : GSH.Sites.Scale}

open GSH.Incidence GSH.Mixed.PacketSpec
variable {p : Param} {U : GSH.Beacon.Tables p} {n b : Nat}
  {D₀ : GSH.Beacon.Ports U n} {Aux : Type}
  {T : Action α M V} {R : Raw α g} {C : Code α M}
  {F : Almanac T R s C L (Record D₀ M V b Aux)}
  {w v : Journal α M (Record D₀ M V b Aux) g.d}
  {a c z : PortRef α M V D₀ b Aux g.d}
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {o : Ticket p M V} {d₀ : Bid p M V}

open Almanac
namespace Similar
variable (h : Similar J E A w v)
include h


theorem travel (a : J.Generated o) (k : F.Travel w t i j o) : F.Travel v t i j o := by
  have g := h.get.2.2.2.2.2.2.2.1 o a
  refine ⟨h.ok.mp k.1,k.2.1,k.2.2.1,?_⟩
  rcases k.2.2.2 with m|l
  · exact Or.inl ⟨m.1,((iff_of_eq (h.get.2.2.1.atCut t i)).mp ⟨k.1,m.2.1⟩).2,
      ((iff_of_eq (g.1.atCuts t k.within.1)).mp ⟨k.1,m.2.2⟩).2⟩
  exact Or.inr ⟨l.1,l.2.1,((iff_of_eq (g.2.atCut t i)).mp ⟨k.1,l.2.2⟩).2⟩

theorem submitted (k : J.applyFor E w u t i j d₀) : J.applyFor E v u t i j d₀ := by
  obtain ⟨a,o,d,k,rfl⟩ := k
  exact ⟨a,o,(h.same_draw u i a).symm.trans d,h.travel (Dispatching.possible d) k,rfl⟩

theorem rewrite (x y : Incidence.Program α M V D₀ b Aux g.d) (r : Recent p) :
    A.read (F.rebuild w r x y)=A.read (F.rebuild v r x y) := by
  have e : Reissue F r w v := h.get.2.2.2.2.2.2.2.2.2.2 r
  by_cases k : F.rewriteable w r x y
  · obtain ⟨a,b,c,rfl,l⟩ := k
    rw [Almanac.rebuild_yes l,Almanac.rebuild_yes ((e ..).mp l)]
    simp only [List.append_assoc]
    exact h.same _
  have t : ¬F.rewriteable v r x y := by
    rintro ⟨a,b,c,rfl,l⟩
    exact k ⟨_,_,_,rfl,(e ..).mpr l⟩
  rw [rebuild_no k,rebuild_no t]
  exact h.same _

theorem release (x y : Incidence.Program α M V D₀ b Aux g.d) (d₀ : Mandate p M V) :
    A.read (d₀.entered F w x y)=A.read (d₀.entered F v x y) := by
  unfold Mandate.entered
  split
  · exact h.rewrite ..
  exact h.same _

theorem notify (k : permitted L (attach w t)) (i : Nat) :
    d₀.plan.notify F w A t i=d₀.plan.notify F v A t i := by
  unfold Mandate.notify capElapsed
  rw [h.release,h.residue,ite_eq_left k,ite_eq_left (h.ok.mp k),h.elapsed_read k,
    h.get.2.2.2.2.2.2.2.2.1.atCut t i]

theorem ready (k : J.applyFor E w u t i j d₀) :
    Shots.ready F w m t i j d₀ ↔ Shots.ready F v m t i j d₀ := by
  have e (r : Nat) := h.cumulative k.perm (gap.valid t r)
  unfold Shots.ready point
  have a := e (i-1)
  have b := e j
  exact or_congr Iff.rfl (or_congr Iff.rfl (by omega))

theorem ask (u : Start p M V) (t : Incidence.Program α M V D₀ b Aux g.d) (i : Nat) :
    (J.record E A w u t).request i=(J.record E A v u t).request i := by
  by_cases k : ∃ j d₀, J.applyFor E w u t i j d₀
  · obtain ⟨j,d₀,k⟩ := k
    rw [Dispatching.charge k,Dispatching.charge (h.submitted k)]
    unfold Shots.report
    simp only [h.ready k,Almanac.writer,h.notify (d₀:=d₀) k.perm]
  have none : ¬∃ r : Nat × Bid p M V, J.applyFor E w u t i r.1 r.2 :=
    fun ⟨_,o⟩ => k ⟨_,_,o⟩
  have nothere : ¬∃ r : Nat × Bid p M V, J.applyFor E v u t i r.1 r.2 :=
    fun ⟨_,o⟩ => k ⟨_,_,h.symm.submitted o⟩
  unfold Dispatching.record Ledger.book
  dsimp only
  rw [Shots.request,dite_eq_right none,Shots.request,dite_eq_right nothere]
  rfl

end Similar
end
end GSH.Mixed.Cold

