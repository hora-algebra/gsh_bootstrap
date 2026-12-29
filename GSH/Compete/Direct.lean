module

public import GSH.Compete.Ordinary

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

open Mix Mix.Rounding
variable {y₀ p₀ j₀ c₀ v₀ ρ κ w₀ l₀ d₀ : Int}
    {t' : S.tag} {b₀ : Bool} {Y₀ : S.tag → Prop}

variable {h' : H} {i : S.tag} {pad drop tail : Int}

variable {Ys reach : Int}

variable {B : Type} {o₀ : Survey A} {u₀ : Option (Survey A)}

variable {k' v' δ' : Int}

namespace Circuit
variable (W : Circuit L C₀ N)
    {b' : Int} {i' : S.tag}

variable {src : Inlet C₁ N W.reg j g W.step x left c₀ t u e α h a₁}
    {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

variable {r₁ d₁ x₁ v₁ y₁ u₁ : Int} {trace : Int → Int} {opt : Option S.tag}
   {o₁ : Survey A} {j₁ : S.tag}

variable {z' : Int} {mark : Stamp L.Q} {χ : Block S L.Q}
  {s₀ : Short L.Q o₀.q o₀.phase} {s₁ : Short L.Q o₁.q o₁.phase}

open Mix.Tiles
variable {screen : Grid} {span : Int} {ζ : Int → Int} {c₁ x₂ : Int}

def coveredView (o : Survey A) (z : Int) (i t' : S.tag) :=
  W.promised o i t' ∧
  (o.later=true → ∃ j screen span x r c₀ v e y opt,
    W.Clash o j screen span x z r c₀ v e y i t' opt ∧ W.Review o j screen r c₀ y i t' opt)

structure Passes (o : Option (Survey A)) (z v y : Int) (i t' : S.tag) : Prop where
  left : S.F.L i v
  right : S.F.R t' y
  angle : Physical.Near S.F.N G.D v y z
  short : S.F.N≤W.reach
  long : 2*π.d≤π.Z
  look : ∀ s, o=some s → W.coveredView s z i t'

namespace Passes
variable {W} (a : W.Passes u₀ z v y i t')
include a

theorem open_lane (C₁ : Harness C₀ π) (send : TPoint W.Ys → B) (ne : i≠t')
    (f : High.Line A) :
    S.Pass (W.calls send none z u₀) f z := by
  have then_ : informed C₀ N B z u₀=none := by
    cases u₀ with
    | none => rfl
    | some o => exact W.no_message C₁ B (a.look o rfl).1 a.left a.right ne a.angle
  have end_ : W.selected u₀ z=none := by
    cases u₀ with
    | none => apply dite_eq_right; rintro ⟨_,_,e,_⟩;contradiction
    | some o =>
      cases m : o.later
      · exact W.vacantBallot m
      · obtain ⟨j,s,l,x,r,c,v,e,y,d,q,t⟩ := (a.look o rfl).2 m
        exact q.no_hit t a.short a.long ne
  exact ⟨rfl,by simp [Station.quiet,calls,then_],by simp [Station.quiet,calls,terminal,end_]⟩

theorem extra (C₁ : Harness C₀ π) (send : TPoint W.Ys → B)
    (ne : i≠t') {key : G.J}
    (west : PowerTrials.West (S.X.atKey key) S.B i v δ m (High.cut f 0 δ))
    (u : Int) (stamp : M) :
    Station.payment (T:=T) (pair (S.west i) (S.east t')) none stamp
      (S.issued (W.calls send none z u₀) f z u stamp) :=
  S.extra _ (a.open_lane C₁ send ne f) ne west a.right a.angle stamp

theorem ordinary (C₁ : Harness C₀ π) (send : TPoint W.Ys → B)
    (ne : i≠t')
    (west : S.G.left i v (High.cut f 0 v))
    (east : S.G.right t' g y)
    (same : Mix.Period.Same 0 (30*S.F.N) (High.shift f v) g)
    (u : Int) (stamp : M) :
    Station.payment (T:=T) (pair (S.west i) (S.east t')) none stamp
      (S.issued (W.calls send none z u₀) f z u stamp) :=
  S.ordinary _ (a.open_lane C₁ send ne f) ne west east same a.angle stamp

end Passes
end Circuit
end
end GSH.Terminal
