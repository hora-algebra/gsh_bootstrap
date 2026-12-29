module

public import GSH.Shelter.Interrupt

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

/-- Meaning of I=1 for the actually selected first nonsmall answer.
The intrinsic criterion has no other dependence on the selected tag. -/
def Inner (S : Station K G) (family : High.Family K.n) (f g : High.Line A) (x : Int) :=
  family.late=true → Same (x+(S.F.lev (family.h.val+1)).W) (x+gate S) f g

def opening (S : Station K G) (family : High.Family K.n) (x ℓ : Int) :=
  if family.late then min ℓ (x+(S.F.lev (family.h.val+1)).W) else ℓ

theorem original {W : Circuit L C₀ N} (intro : covers S family x ℓ)
    (h : W.Harbor f good x j g ℓ r left m) :
    Inner S family f g x := by
  intro a i lo hi
  have := h.space;have := S.width_bounds;have := W.high;have := W.wide
  have := intro.2 a
  unfold gate at hi
  exact h.spell.word i (by omega) (by omega)

theorem clip (k : Inner S family f g x)
    (u : ℓ≤x+gate S) (same : Same ℓ r f g) :
    Same (opening S family x ℓ) r f g := by
  intro i a b
  by_cases l : ℓ≤i
  · exact same i l b
  have h : family.late=true := by
    unfold opening at a
    split at a
    · assumption
    · omega
  rw [opening,ite_eq_left h] at a
  exact k h i (by omega) (by omega)

theorem narrower (family : High.Family K.n) (x ℓ : Int) :
    opening S family x ℓ≤ℓ ∧ (family.late=true →
      opening S family x ℓ≤x+(S.F.lev (family.h.val+1)).W) := by
  unfold opening
  split
  · exact ⟨by omega,fun _ => by omega⟩
  · exact ⟨Int.le_refl _,fun e => by contradiction⟩

def format (S : Station K G) (family : High.Family K.n) (f g : High.Line A)
    (x : Int) (role : Physical.Role K.n) (q m : Int) :=
  (Inner S family f g x ∧ role=.inner ∧ m=q*K.τ) ∨
  (¬Inner S family f g x ∧ role=.outer ∧ m=(S.F.lev K.n).L)

theorem enter (h : W.Local) (tune : Pilot.Tune G a₀)
    (room : S.Room L f x π.d δ)
    (u : W.Harbor f good x j g ℓ r left m) (small : j.q≤L.Q)
    (shape : S.Shape (High.shift f x) z family) :
    ∃ role v l, format S family f g x role j.q v ∧
      Orbit.Stretch L f g j.q π.d l r ∧ 3*(L.k+j.q)≤δ ∧ π.d≤Clock.trigger δ ∧
      PowerTrials.Mode S.B role v ∧ S.cert f x z j.q l r v ∧ S.Outer L j.q π.d x l r := by
  have e := u.onset.2;unfold gate at e
  have w := S.width_bounds
  have ht : j.q≤G.Q₀ := Int.le_trans small C₀.small
  by_cases k : Inner S family f g x
  · have b := narrower (S:=S) family x ℓ
    obtain ⟨w₀,outer,ends,a,b'⟩ := S.smallStretch room h.prep small u.spell.least
      (clip k u.onset.2 u.spell.word) (by omega) (u.endroom h)
    have cert := S.inner shape (S.small_room h.prep small j.pos).1 j.pos b.2 ends
    exact ⟨.inner,_,_,.inl ⟨k,rfl,rfl⟩,w₀,a,b',
      .inl ⟨rfl,j.q,j.pos,tune.cutoff.symm ▸ small,rfl⟩,cert,outer⟩
  · obtain ⟨w₀,outer,_,a,b⟩ := S.smallStretch room h.prep small u.spell.least
      u.spell.word (by omega) (u.endroom h)
    exact ⟨.outer,_,_,.inr ⟨k,rfl,rfl⟩,w₀,a,b,.inr ⟨.inl rfl,rfl⟩,.inr rfl,outer⟩

end Circuit
end
end GSH.Terminal

