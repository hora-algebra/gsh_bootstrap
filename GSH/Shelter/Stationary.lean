module

public import GSH.Shelter.Backup

@[expose] public section

set_option autoImplicit false
namespace GSH.Terminal
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock Wiring
variable {A M V P I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto : Int → Prop} {Δ : Int → Prop}
variable {k left α Z e num step : Int} {t : S.tag}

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

variable {vid : TPoint W.Ys → B} {α₀ α₁ : Out p M V} {val : M}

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


variable {live : Int → Prop} {u' v' v₂ a₀' qa y' δ₀ : Int}

/-- Availability when either positive activation is too short or a
small gate excludes the whole positive family. -/
theorem stationary
    (h : W.Local) (a : Digit S.F.N z)
    (clock : Clock D a₀) (tune : Pilot.Tune G a₀)
    (room : S.Room L f x π.d δ) (shape : S.Shape (High.shift f x) z family)
    (u : W.Harbor f good x j g ℓ r left m)
    (small : j.q≤L.Q) (loss : W.Spent (j:=j) x r m)
    (J₀ : Instructions D M V) (screen : Grid) (O : Option (Survey A)) :
    ∃ role k, format S family f g x role j.q k ∧ Nonempty
      (clock.Spares J₀.requests f δ π.d 0
        (W.Standby f good screen j g x z r left m k role J₀.call (W.display O z))) := by
  obtain ⟨role,k,l,kind,d,one,v,mode,certificate,ok⟩ :=
    W.enter h tune room u small shape
  let o := scene f g j.q r
  let shade : Header D M V → Prop := fun h => h.banned=N.colorList j (r-(x+z))
  let screen₀ := piece S screen
  obtain ⟨shield⟩ := W.supply (trace:=screen₀) h.budget.list h.budget.digit o x r z O
  have short : Short L.Q j.q g := ⟨u.spell.least,small⟩
  have desired : role=.inner ∨ role=.outer := kind.imp (fun k => k.2.1) (fun k => k.2.1)
  have menu : ∃ k, k.call=J₀.call ∧ shade k :=
    ⟨{ Header.bare D J₀.call with banned := N.colorList j (r-(x+z)) },rfl,rfl⟩
  obtain ⟨seats⟩ := C₀.extras (clock:=clock) (J₀:=J₀) tune d one v mode small
      certificate ok (.ofDigit a) shield h.budget.late short desired
      (W.bank_size screen₀ x z r) shade (fun _ _ _ _ => menu)
  refine ⟨role,k,kind,⟨seats.weaken ?_⟩⟩
  exact fun s c₀ b => W.standby h a u loss short desired b

end Circuit
end
end GSH.Terminal

