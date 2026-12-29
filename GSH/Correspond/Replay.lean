module

public import GSH.Correspond.Narrow
public import GSH.Early.Board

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

def rechecks (o o' : Survey A) (z z' : Int) :=
  ∀ t c w, W.NearHit o z t c w ↔ W.NearHit o' z' t c w

theorem Broad.answers {W : Circuit L C₀ N} (b : W.Broad o₀ o₁ z z')
    (small : W.rechecks o₀ o₁ z z') :
    W.closure (some o₀) z=W.closure (some o₁) z' := by
  funext a;apply propext
  constructor
  · rintro ⟨_,e,h⟩;cases Option.some.inj e
    refine ⟨_,rfl,?_⟩
    exact (or_congr ⟨b.arrives,b.reverse.arrives⟩ (small ..)).mp h
  · rintro ⟨_,e,h⟩;cases Option.some.inj e
    refine ⟨_,rfl,?_⟩
    exact (or_congr ⟨b.arrives,b.reverse.arrives⟩ (small ..)).mpr h

theorem Broad.choice {W : Circuit L C₀ N} (b : W.Broad o₀ o₁ z z')
    (small : W.rechecks o₀ o₁ z z') :
    W.selected (some o₀) z=W.selected (some o₁) z' :=
  congrArg Accuracy.selectOne (b.answers small)

theorem Broad.fixed {W : Circuit L C₀ N} (b : W.Broad o₀ o₁ z z')
    (small : W.rechecks o₀ o₁ z z') (send : TPoint W.Ys → B) :
    W.terminal send z (some o₀)=W.terminal send z' (some o₁) := by
  rw [terminal,b.choice small,terminal]


theorem vacantBallot (no : o₀.later=false) :
    W.selected (some o₀) z=none := by
  apply dite_eq_right
  rintro ⟨a,v,e,h⟩
  cases Option.some.inj e
  rcases h with ⟨_,_,_,s,_⟩ | ⟨_,_,_,_,_,s,_⟩
  · exact Bool.false_ne_true (no.symm.trans s.1.live)
  · exact Bool.false_ne_true (no.symm.trans s.live)

theorem noSmall (large : L.Q<o₀.q) : ¬W.NearHit o₀ z t α₀ w := by
  rintro ⟨s,_⟩
  exact Int.not_lt_of_ge s.small large

theorem off (first : ∀ t c w, ¬W.NearHit o₀ z t c w)
    (second : ∀ t c w, ¬W.NearHit o₁ z' t c w) : W.rechecks o₀ o₁ z z' :=
  fun t c w => iff_of_false (first t c w) (second t c w)

end Circuit
end
end GSH.Terminal
