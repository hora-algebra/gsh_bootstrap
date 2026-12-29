module

public import GSH.Dispatch.Agreements

@[expose] public section

/-!
Agreement tests for every physical realization of the planned
trial. The continuation test can be chosen at the site, after
the actual physical placement. Its validity for the actual
command suffices for all alternative readings.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}

variable {j : P.J} {veto display : Int → Prop}
  {W : Assembly.Protection S.B veto display} {point₀ : PowerTrials.Point S.B z}
  {b : P.B} {u : Int} {a₀ : Fin P.copies} {test : Test p M V H}

abbrev selected (j : P.J) (f : High.Line A) (z : Int) (q : Family K.n) :=
  PowerTrials.Plan (S.X.atKey j) S.B (S.screen c z).rule
    (request (first (S.name j)) (last (S.name j))) f z q

theorem selection (clean : c.mark=none) (j : P.J) (f : High.Line A) (z : Int) :
    ∃ q, Nonempty (S.selected c j f z q) := by
  refine S.G.ordinary_choice ?_ f z _
  exact (S.screen c z).charged clean (S.G.allowance S.combine _)

variable {q : Family K.n} {D₁ : S.B.Draft z (.ordinary q) j b u}
    {offset : Int} {plan : S.selected c j f z q}

theorem ready
    (g : (PowerTrials.Plan.order plan D₁ point₀ W offset).Issued a₀ t x y)
    (off : S.F.offset t=offset) :
    S.read t=S.name j ∧ S.G.left t x (cut f 0 x) ∧
    ∀ h, Mix.Period.Same 0 (30*S.F.N) (shift f x) h →
      S.G.right t h y ∧
      ∀ r, 10*S.F.N≤r → r≤24*S.F.N →
      ∀ test, S.honest c f z (x+r) test →
        S.accepts (S.screen c z).rule t h y r test := by
  have cmd : S.read t=S.name j := S.agrees g.1.1
  obtain ⟨l,other⟩ := PowerTrials.Plan.usable g off
  refine ⟨cmd,l,fun h same => ⟨(other _ same).1,?_⟩⟩
  intro r lo hi test ok ans he
  have e : (S.F.lev K.n).M≤x+r := by
    have := (S.F.left g.1.2.2.1).1
    have := S.F.level (Nat.le_refl K.n)
    omega
  apply S.valid_of_honest c e ok
  unfold west east
  rw [cmd]
  exact (other _ same).2 _ lo hi _ he

variable {relation : Int → Int → Prop} {role : Physical.Role K.n}
    {D₂ : S.B.Draft z role j b u} {mode : Mode S.B role m}
    {a₂ : Batch (S.X.atKey j) S.B f z m relation}

theorem more
    (g : (Batch.order a₂ D₂ mode point₀ W).Issued a₀ t x y) (d : relation x δ) :
    S.read t=S.name j ∧ West (S.X.atKey j) S.B t x δ m (cut f 0 δ) ∧
    ∀ h, Mix.Period.Same 0 (30*S.F.N) (shift f δ) h →
      East (S.X.atKey j) S.B t y m h ∧
      ∀ r, δ≤r → ∀ test, S.honest c f z r test →
        S.valid t test (S.resume (S.screen c z).rule t (block T f δ r)) := by
  obtain ⟨l,other⟩ := Batch.selected g d
  refine ⟨S.agrees g.1.1,l,fun h same => ⟨other _ same,?_⟩⟩
  intro r le test ok
  have hit : S.resume (S.screen c z).rule t (block T f δ r)=S.result c f z r :=
    West.replay _ l (other _ same) g.1.2.2.2.2 le
  rw [hit]
  exact S.valid_of_honest c (Int.le_trans l.2.2.2.1 le) ok (.inl rfl)
end Station
end
end GSH.Dispatch
