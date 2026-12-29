module

public import GSH.Lookout.Tests

@[expose] public section

set_option autoImplicit false
namespace GSH.Dispatch.Clock
open Mixed.PacketSpec
variable {A V M : Type} {p : Param} {U : Beacon.Tables p} {n : Nat}
    {D : Beacon.Ports U n} {L : Orbit.Lamp A} {a : Orbit.Factors L}
    {C : Clock D a} {f : High.Line A} {d j δ : Int} {v : Fin n → D.Request}
    {P Q : Fin n → Int → Prop}

def Spares.weaken (h : Spares C v f δ d j P) (k : ∀ s u, P s u → Q s u) :
    Spares C v f δ d j Q :=
  ⟨h.spot,h.separate,h.pass,fun s => k _ _ (h.taken s),h.calibrated,h.centers⟩

end GSH.Dispatch.Clock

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

variable {cmd : Station.Calls p M V B K.n}
   {display : Int → Prop}


def ordinary (cmd : Station.Calls p M V B K.n) (name : Call p M V)
    (f : High.Line A) (good : Int → Prop) (screen : Grid) (x z : Int)
    (family : High.Family K.n) (display : Int → Prop) (_slot : Fin n) (c₀ : Int) :=
  ∃ t y veto, S.Real cmd name (High.shift f x) z family veto display t (c₀-x) y ∧
    W.exam f good screen c₀ t

theorem enough
    (limit : 2*(bound L+1)≤G.K) (size : S.F.N≤π.Z)
    (name : Call p M V) (f : High.Line A) (good : Int → Prop) (screen : Grid)
    (x : Int) (cal : Digit S.F.N z) :
    ∃ (h : Header D M V) (veto : Int → Prop), h.call=name ∧ Mix.Small veto G.K ∧
      ∀ t c₀, S.F.L t (c₀-x) → C₀.label t=h →
      (∀ b, veto b → ¬S.B.marked b t.1) → W.exam f good screen c₀ t := by
  by_cases seen : ∃ u j g r, Digit S.F.N (u-x) ∧ W.scopeAt f good u j g r
  · obtain ⟨d,j,g,r,p,b⟩ := seen
    let o := scene f g j.q r
    let v := W.pool o r x (piece S screen)
    refine ⟨{ Header.bare D name with banned := N.colorList j (r-(x+z)) },v,rfl,
      (W.pool_cost o r x (piece S screen)).mono limit,?_⟩
    intro t c₀ left e has pitch g' r₁ read
    have a : 0<c₀-x ∧ 1000*(c₀-x)<S.F.N := S.B.leftShort left
    have := p.1;have := p.2
    obtain ⟨rfl,rfl,rfl⟩ := b.common read (by omega) (by omega)
    constructor
    · exact ordinary_marks t j (by omega) left cal size (congrArg Header.banned e)
    · exact W.intended (u:=c₀-x) ⟨by omega,by omega⟩ (by omega) (fun _ _ => rfl) has
  · refine ⟨Header.bare D name,fun _ => False,rfl,Mix.Small.empty (fun _ h => h),?_⟩
    intro t c₀ left _ _ j g r read
    have a : 0<c₀-x ∧ 1000*(c₀-x)<S.F.N := S.B.leftShort left
    exact False.elim (seen ⟨c₀,j,g,r,⟨by omega,by omega⟩,read⟩)

end Circuit
end
end GSH.Terminal

