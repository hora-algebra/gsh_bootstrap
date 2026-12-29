module

public import GSH.Compete.Distances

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

/-- Prefix and shift geometry at an earlier unmarked contact.
The right projection can agree or disagree, including the high
case where both arms have the same coarse report. -/
structure Clash (o : Survey A) (j : Pitch π) (screen : Grid)
    (span x z r c₀ v e y : Int) (i t' : S.tag) (opt : Option S.tag)
    : Prop extends W.Scope (j:=j) o x z r c₀ v e opt where
  left : S.F.L i v
  right : Receiver S screen c₀ t' y
  grid : W.Vantage o screen span x z
  turn : ∀ a, x-S.F.N≤a → a≤x+S.F.N+W.reach →
    screen (a+e*W.step)=(screen a).move (e*W.step)
  atBreak : ∀ a, -(300*W.Ys)≤a ∧ a≤300*W.Ys → o.east a=piece S screen (r+a)
  source : (e=0 ∧ opt=none) ∨
    opt=some i ∧ (S.F.info i).1=.positive ∧ Guards.Lift W.reg.book W.reg.m e i v ∧
      10*W.Ys≤r-c₀ ∧
      ∀ s : Short L.Q o.q o.phase, (own C₀ i).atPhase s.typeOf (s.phase (c₀-r))

namespace Clash
variable {W} (b : W.Clash o₀ j screen span x z r c₀ v e y i t' opt)
include b

theorem angle : Physical.Near S.F.N G.D v y z := by
  have n := W.size;have h := b.grid.offset
  have a := b.right.physical b.grid.valid (by have := b.grid.spread;omega)
    b.left (x:=x+e*W.step) (by have := b.start;omega)
  rwa [piece,distance_move G.D S.F.N (b.turn x (by omega) (by omega)),
    ←show z=distance G.D S.F.N screen x from b.grid.site] at a

theorem honest (trueView : ∀ a, nearby S a → ζ a=piece S screen (c₀+a)) :
    ∀ a, center S z a → o₀.head a=ζ (a+z-v) :=
  b.grid.honor b.rate b.start trueView
    (fun a l h => b.turn a l (by have := b.grid.offset;omega))

theorem deep : e=0 ∨ 10*W.Ys≤r-c₀ := by
  rcases b.source with c | q
  · exact .inl c.1
  · exact .inr q.2.2.2.1

theorem later (f : W.Far o₀ z t α₀ w) :
    L.Q<j.q ∧ W.step<2*(r-c₀) := by
  obtain ⟨m,_,_,_,_,_,late,_⟩ := b.toScope.broad f b.deep
  exact ⟨m,late⟩

theorem broad (f : W.Far o₀ z t α₀ w)
    (test : permit N W.reg false t' u W.step (r-c₀)) :
    i=t' := by
  have e := b.toScope.broad_positive f b.deep test
  rcases b.source with a|q
  · rw [a.2] at e;contradiction
  · exact Option.some.inj (q.1.symm.trans e.symm)

theorem ordinary (f : W.Far o₀ z t α₀ w)
    (early : opt=none)
    (truth : ∀ a, nearby S a → ζ a=piece S screen (c₀+a))
    (test : W.inspect o₀ (r-c₀) ζ t') : i=t' :=
  b.toScope.broad_unshifted f early (b.honest truth) test b.left b.right.1 b.angle

end Clash
end Circuit
end
end GSH.Terminal
