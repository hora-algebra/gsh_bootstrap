module

public import GSH.Dispatch.Spares

@[expose] public section

/-!
Apply the detector budget to actual spares. The observations
on each side that trigger a detector may depend on the selected
location. The encoded lists in the shared request are fixed.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
namespace Clock
variable {C : Clock D a} {x b : Int} {J : Instructions D M V}
  {O : Lists p} {Q : Fin n → Int → Prop}

structure Views (D : Ports U n) where
  visible : Int → Int → Prop
  onW : Int → D.Item → Prop
  onE : Int → D.Item → Prop
  near : Int → Prop

namespace Spares
variable (H : C.Spares J.requests f δ d j Q) (Vw : Views D)

def family (O : Lists p) (x b : Int) : D.Family L.k where
  first := x
  anchor := b
  spacing := δ
  marker := L.right f
  wide := C.coarse
  spot := H.spot
  visible s := Vw.visible (H.spot s)
  back _ := O.back
  ahead _ := O.ahead
  onW s := Vw.onW (H.spot s)
  onE s := Vw.onE (H.spot s)
  near s := Vw.near (H.spot s)

structure Limited : Prop where
  seen : Mix.Small (fun t => ∃ s, Vw.visible (H.spot s) t) p.B
  later : Mix.Small (fun i => ∃ s, Vw.onE (H.spot s) i) p.B
  earlier : Mix.Small (fun i => ∃ s, Vw.onW (H.spot s) i) p.B

theorem supports (ready : J.Ready O x b) (s : Fin n) :
    J.shows O x b s (L.right f) (H.spot s) :=
  ready.seen s _ _ (H.calibrated s).1

theorem coverage (ready : J.Ready O x b) (look : H.Limited Vw) :
    (H.family Vw O x b).Covered := by
  refine ⟨Int.le_of_lt L.kp,H.separate,?_,?_,look.seen,look.later,look.earlier,?_⟩
  · intro s
    exact ⟨_,(H.supports ready s).2.2.2.1,ready.last s⟩
  · intro s
    exact ⟨_,(H.supports ready s).2.2.1,ready.first s⟩
  intro i _ _
  exact C.clears H.centers ready.last i.goal.finish

variable {I : Type} {A₀ : GSH.Recall.Line} {P : GSH.Recall.Path A₀}
  {Δ k i q b₀ x₀ : Nat} {cat : Beacon.Catalog p} {B : Control.Book I}
  {length : Nat} {W : GSH.Recall.Intervals length} {post : Option Nat}
  {θ : Bool} {input output : V} {action : HAction p M V}

theorem use (sel : Chosen cat U P B W Δ k i q post)
    (ok : J.For O P Δ i q b₀ post θ input output action)
    (look : H.Limited Vw)
    (obs : (H.family Vw O (P.time i) b₀).Observes cat Δ k (P.cost Δ i))
    (size : Ports.required p≤n) :
    ∃ s, (H.family Vw O (P.time i) b₀).free s ∧ Q s (H.spot s) ∧
     L.tests d j f (H.spot s) ∧ J.shows O (P.time i) b₀ s (L.right f) (H.spot s) ∧
     ∀ t, Mix.Microscopic.Next (L.right f) (H.spot s) t →
        δ≤5*(t-H.spot s) → C.fixed (J.requests s) (H.spot s) t := by
  obtain ⟨s,e⟩ := sel.spare _ obs (H.coverage Vw ok.orders look) size
  exact ⟨s,e,H.taken s,H.pass s,H.supports ok.orders s,(H.calibrated s).2⟩

end Spares
end Clock
end
end GSH.Dispatch
