module

public import GSH.Lookout.Sight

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

variable {good : Int → Prop} {f' g' : High.Line A} {pitch : Pitch π}
    {len len' dist mark₀ mark₁ : Int} {family : High.Family K.n}

open Mix.Period

/-- Auxiliary chart relative to the distant first break. The three fields
count, phase and letters are the only ones used for an inspection. -/
def scene (f g : High.Line A) (q r : Int) : Survey A :=
  ⟨q,0,false,false,false,fun _ => 0,High.shift g r,High.shift f r,fun _ => 0,fun _ => 0⟩

def history (S : Station K G) (screen : Grid) (c₀ : Int) : Int → Int :=
  fun a => piece S screen (c₀+a)

theorem aperture_true (screen : Grid) (c₀ r : Int) :
    W.aperture screen r c₀ (history S screen c₀) :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩

/-- Unilateral reading on the ordinary angular right. -/
def exam (f : High.Line A) (good : Int → Prop) (screen : Grid)
    (c₀ : Int) (t' : S.tag) :=
  ∀ j g r, W.scopeAt f good c₀ j g r →
      N.sufficient j (r-c₀) (omitGroup π t') (C₀.label t').banned ∧
      W.inspect (scene f g j.q r) (r-c₀) (history S screen c₀) t'

/-- The separate veto starting at the small offset M₁. -/
def restriction (f : High.Line A) (good : Int → Prop) (M₁ c₀ : Int) :=
  ∀ (j : Pitch π) g r, j.q≤L.Q → W.step<2*(r-c₀) →
    Sight f good (c₀+M₁) (3*W.Ys) j g r → ¬N.banOrd ((r-c₀)/j.q)


theorem reviewed
    (read : W.exam f good screen c₀ t')
    (nom : W.look f good x z j g r)
    (cal : Digit S.F.N z) (cut : c₀=x+v) (age : S.F.L i v)
    (same : Shared π.d o₀ (scene f g j.q r))
    (off : opt=none)
    (run : o₀.extra=true → ∀ _ : Short L.Q o₀.q o₀.phase, W.step<2*(r-c₀) →
      Sight f good (c₀+m) (3*W.Ys) j g r)
    (ban : W.restriction f good m c₀) :
    W.Review o₀ j screen r c₀ y i t' opt := by
  have bound : 0<v ∧ 1000*v<S.F.N := S.B.leftShort age
  have a := nom.scopeAt cal (u:=v) ⟨by omega,by omega⟩ cut
  refine ⟨fun _ _ => .inl ⟨off,history S screen c₀,fun _ _ => rfl,
      W.shared_inspection same (read j g r a).2⟩,?_⟩
  intro extra s
  refine .inl ⟨off,fun fine => ban j g r ?_ fine (run extra s fine)⟩
  exact Int.le_trans (Int.le_of_eq same.count.symm) s.small

theorem promised_ordinary
    (read : W.exam f good screen c₀ t')
    (nom : W.look f good x z j g r)
    (cal : Digit S.F.N z) (cut : c₀=x+v) (age : S.F.L i v)
    (rep : o₀.represent N j (r-(x+z))) (size : S.F.N≤π.Z) :
    W.promised o₀ i t' := by
  have bound : 0<v ∧ 1000*v<S.F.N := S.B.leftShort age
  exact W.spoken rep cut size cal age
    (fun _ => (read _ _ _ (nom.scopeAt cal (u:=v) ⟨by omega,by omega⟩ cut)).1)

end Circuit
end
end GSH.Terminal

