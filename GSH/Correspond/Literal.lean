module

public import GSH.Correspond.Replay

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

theorem announce (C₀ : Equipment S D L.Q) (B : Type)
    (first : o₀.represent N j w)
    (second : o₁.represent N j w)
    (active : o₀.informed=o₁.informed)
    (left : S.F.L i v) (left' : S.F.L i v') (right : S.F.R i y) :
    informed C₀ N B (v+y) (some o₀)=informed C₀ N B (v'+y) (some o₁) := by
  cases flag : o₀.informed
  · rw [not_stated _ _ _ _ flag,not_stated _ _ _ _ (active.symm.trans flag)]
  · rw [stated _ _ _ first flag,stated _ _ _ second (active.symm.trans flag),
      indication,indication,Terminal.same C₀ left left' right]

theorem invariant (send : TPoint W.Ys → B)
    (mark₀ : Option (Pulse.Directed (Call p M V) V B))
    (first : o₀.represent N j w)
    (second : o₁.represent N j w)
    (active : o₀.informed=o₁.informed)
    (left : S.F.L i v) (left' : S.F.L i v') (right : S.F.R i y)
    (live : o₀.later=o₁.later)
    (rec : o₀.later=true →
      Exposed S π.d o₀ o₁ (v+y) (v'+y) ∧ W.promise i o₀ (v+y) y ∧
        W.rechecks o₀ o₁ (v+y) (v'+y)) :
    W.calls send mark₀ (v+y) (some o₀)=W.calls send mark₀ (v'+y) (some o₁) := by
  rw [calls,calls,announce C₀ B first second active left left' right]
  congr 1
  cases h : o₀.later
  · rw [terminal,terminal,W.vacantBallot h,W.vacantBallot (live.symm.trans h)]
  · obtain ⟨b,k,f⟩ := rec h
    exact (W.staticAgreement b (first.2.trans second.2.symm) rfl left' k).fixed f send

theorem unshifted (send : TPoint W.Ys → B)
    (mark₀ : Option (Pulse.Directed (Call p M V) V B))
    (first : o₀.represent N j w)
    (second : o₁.represent N j w)
    (active : o₀.informed=o₁.informed)
    (left : S.F.L i v) (left' : S.F.L i v') (right : S.F.R i y)
    (live : o₀.later=o₁.later)
    (small : o₀.later=true → j.q≤L.Q →
      W.Central o₀ o₁ i v v' y ∨
      (Exposed S π.d o₀ o₁ (v+y) (v'+y) ∧
       (∀ t c w, ¬W.NearHit o₀ (v+y) t c w) ∧ (∀ t c w, ¬W.NearHit o₁ (v'+y) t c w)))
    (big : o₀.later=true → L.Q<j.q →
      Exposed S π.d o₀ o₁ (v+y) (v'+y) ∧ W.promise i o₀ (v+y) y) :
    W.calls send mark₀ (v+y) (some o₀)=W.calls send mark₀ (v'+y) (some o₁) := by
  apply W.invariant send mark₀ first second active left left' right live
  intro r
  by_cases h : j.q≤L.Q
  · have no : W.promise i o₀ (v+y) y := by
      intro m
      rw [first.1] at m
      exact False.elim (Int.not_lt_of_ge h m)
    rcases small r h with a|⟨b,p,q⟩
    · exact ⟨a.toExposed,no,fun _ _ _ => a.iff_hit⟩
    · exact ⟨b,no,W.off p q⟩
  · have f := Int.lt_of_not_ge h
    obtain ⟨a,b⟩ := big r f
    exact ⟨a,b,W.off (fun _ _ _ => W.noSmall (first.1.symm ▸ f))
      (fun _ _ _ => W.noSmall (second.1.symm ▸ f))⟩

end Circuit
end
end GSH.Terminal
