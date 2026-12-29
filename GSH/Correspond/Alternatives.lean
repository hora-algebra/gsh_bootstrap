module

public import GSH.Correspond.Rebase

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

/-- Exact raw projections for arbitrary agreeing contexts.
The non-inner requirement is needed only for a large necklace. -/
def promise (i : S.tag) (o : Survey A) (z y : Int) :=
  L.Q<o.q → (S.F.info i).1≠.inner ∧ S.exactTests i (W.display (some o) z) z y

theorem attach (h : Exposed S π.d o₀ o₁ z z')
    (agree : W.promise i o₀ z y)
    (left : S.F.L i v') (sum : v'+y=z')
    (twin : ∀ t u δ, W.delivered o₀ t u δ ↔ W.delivered o₁ t u δ) :
    W.Broad o₀ o₁ z z' :=
  ⟨h,twin,fun a => sum ▸ (agree a).2 (agree a).1 _ left⟩

theorem shiftAgreement
    (h : Exposed S π.d o₀ o₁ z z')
    (base : W.Scope (j:=j) o₀ x z r c₀ v e opt)
    (other : W.Scope (j:=j) o₁ x₁ z' r c₀ v' k' opt)
    (sum : v+y=z) (sum' : v'+y=z')
    (deep : 10*W.Ys≤r-c₀)
    (screen : L.Q<j.q → permit N W.reg false i y₀ W.step (r-c₀))
    (left : S.F.L i v') (agree : W.promise i o₀ z y) :
    W.Broad o₀ o₁ z z' := by
  apply W.attach h agree left sum'
  have a := h.count;have b := h.live;have := base.reading.1
  intro t u δ
  constructor
  · rintro ⟨c,l,f⟩
    exact ⟨b ▸ c,by rw [←a];exact l,W.air base other (by omega) (.inr deep) f
      (screen (by omega))⟩
  · rintro ⟨c,l,f⟩
    exact ⟨b.symm ▸ c,by rw [a];exact l,W.air other base (by omega) (.inr deep) f
      (screen (by omega))⟩

theorem staticAgreement (h : Exposed S π.d o₀ o₁ z z')
    (time : o₀.span%order N=o₁.span%order N)
    (sum' : v'+y=z') (left : S.F.L i v') (agree : W.promise i o₀ z y) :
    W.Broad o₀ o₁ z z' := by
  apply W.attach h agree left sum'
  intro t u δ
  unfold delivered
  rw [h.live,h.count]
  exact and_congr_right (fun _ => and_congr_right
    (fun _ => ⟨Ticket.change W.base time,Ticket.change W.base time.symm⟩))

end Circuit
end
end GSH.Terminal
