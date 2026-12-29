module

public import GSH.Mixed.RankRoad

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
  {i j k q r m : Nat}

open Journal Hot
variable {t t' x y : Incidence.Program α M V D₀ b Aux g.d}

variable {J : Dispatching F} {E : Ledger F} {A : AuditCap α M (Record D₀ M V b Aux) g.d}
    {u : Start p M V} {d₀ : Bid p M V}
variable {B : Stored p M V} {r₀ : Claim p M V A}
    {X : Type} {phi : AnswerKey p M V A → Incidence.Program α M V D₀ b Aux g.d →
      Incidence.Program α M V D₀ b Aux g.d → X}

variable {S S₁ S₂ : RegisterState α M V D₀ b Aux g.d} {z₀ : Mandate p M V}

variable {a c z : PortRef α M V D₀ b Aux g.d}


variable {q' r' j' i' : Nat} {δ : Int}
    {a' c' z' : PortRef α M V D₀ b Aux g.d}
    {m₀ m₁ : Message p}

variable {l l' : Nat}


theorem Parted.evidence {n : Recent p}
    {a u₀ c : Incidence.Program α M V D₀ b Aux g.d}
    (h : Parted F (attach w (a++u₀++c++y)) (attach v (a++u₀++c++y))
      l l' (headAt w) (headAt v))
    (u : Evidence F w n a u₀ c y) :
    Evidence F v n a u₀ c y :=
  ⟨u.1,u.2.1,u.2.2.1,h.valid,
    h.road.trace (F.measured _ h.ok) (F.measured _ h.valid) _ u.2.2.2.2⟩

theorem Parted.rebuild
    (h : Parted F (attach w (x++y)) (attach v (x++y)) l l' (headAt w) (headAt v))
    (n : Recent p) :
    ∃ u, F.rebuild w n x y=w++u ∧ F.rebuild v n x y=v++u ∧ erase u=x := by
  by_cases a : F.rewriteable w n x y
  · obtain ⟨a,b,c,rfl,d⟩ := a
    refine ⟨finish a++finish b++finish c,?_,?_,?_⟩
    · rw [F.rebuild_yes d];simp only [List.append_assoc]
    · rw [F.rebuild_yes (h.evidence d)];simp only [List.append_assoc]
    simp only [erase_add,erase_finish]
  have b : ¬F.rewriteable v n x y := by
    rintro ⟨a',b',c',rfl,d⟩
    exact a ⟨_,_,_,rfl,h.symm.evidence d⟩
  exact ⟨finish x,F.rebuild_no a,F.rebuild_no b,erase_finish x⟩

theorem Parted.entered
    (h : Parted F (attach w (x++y)) (attach v (x++y)) l l' (headAt w) (headAt v))
    (d : Mandate p M V) :
    ∃ u, d.entered F w x y=w++u ∧ d.entered F v x y=v++u ∧ erase u=x := by
  unfold Mandate.entered
  split
  · exact h.rebuild d.history.recent
  exact ⟨plain x,rfl,rfl,returns _⟩

end
end GSH.Mixed.Cold

