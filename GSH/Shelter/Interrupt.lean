module

public import GSH.Shelter.Reserve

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

def covers (S : Station K G) (family : High.Family K.n) (x ℓ : Int) :=
  ℓ≤x+threshold S ∧
    (family.late=true → ℓ≤x+(S.F.lev (family.h.val+1)).W)

/-- Classification after the physical count is known. -/
structure Interruption (f : High.Line A) (good : Int → Prop) (x : Int)
    (family : High.Family K.n) (j : Pitch π) (g : High.Line A)
    (ℓ r left m : Int) : Prop where
  region : W.Harbor f good x j g ℓ r left m
  rescue :
    (30*N.s.C≤m ∧ covers S family x ℓ ∧ (j.q≤L.Q → ¬N.backup m)) ∨
    (j.q≤L.Q ∧ W.Spent (j:=j) x r m)

theorem interruption
    (h : W.Harbor f good x j g ℓ r left m)
    (a : covers S family x ℓ) (early : m<30*N.s.C → j.q≤L.Q) :
    W.Interruption f good x family j g ℓ r left m := by
  refine ⟨h,?_⟩
  by_cases short : m<30*N.s.C
  · exact .inr ⟨early short,.inl short⟩
  by_cases s : j.q≤L.Q ∧ N.backup m
  · exact .inr ⟨s.1,.inr (.inl s.2)⟩
  exact .inl ⟨by omega,a,fun small backup => s ⟨small,backup⟩⟩

theorem clearStarts
    (a : S.F.L t (c₀-x)) (b : (S.F.info t).1=.ordinary family)
    (d : 0≤u' ∧ u'≤G.pad) :
    x≤c₀+u' ∧ c₀+u'≤x+gate S ∧ covers S family x (c₀+u') := by
  have c := ordinaryStart a b (show c₀=x+(c₀-x) by omega)
  have l := primitive c.2.2 (show c₀+u'≤c₀+G.pad by omega)
  have := S.width_bounds
  unfold covers gate threshold at *
  exact ⟨by omega,by omega,by omega,fun _ => by omega⟩

theorem paused
    (h : W.Local) (seen : W.Prospects f good live x)
    (fresh : ∀ a, good a → live a)
    (a : S.F.L t (c₀-x)) (b : (S.F.info t).1=.ordinary family)
    (stop : ¬W.Open f good live c₀) :
    ∃ j g ℓ r left m, W.Interruption f good x family j g ℓ r left m := by
  have := S.width_bounds;have := W.high;have := W.wide;have := W.size
  by_cases big : widePower (N:=N) f live c₀
  · obtain ⟨d,j,g,lo,hi,valid⟩ := big
    obtain ⟨p,q,r⟩ := clearStarts a b ⟨lo,hi⟩
    have long : 100*W.Ys≤j.q*(40*N.s.C) := by
      have s := Int.mul_le_mul_of_nonneg_right (show 1≤j.q from j.pos)
        (show 0≤40*N.s.C by have := N.s.cp;omega)
      rw [Int.one_mul] at s
      have := h.safe
      omega
    obtain ⟨u,v,m,eq,region⟩ := seen _ _ _ _ p q long valid
    exact ⟨_,_,_,_,_,_,W.interruption region r (fun z => False.elim (Int.not_lt.mpr
      (region.huge eq) z))⟩
  by_cases short : W.tinyPower f live c₀
  · obtain ⟨j,g,s,valid⟩ := short
    obtain ⟨p,q,r⟩ := clearStarts (u':=0) a b ⟨Int.le_refl _,Int.le_of_lt G.pp⟩
    rw [Int.add_zero] at p q r
    obtain ⟨u,v,m,_,region⟩ := seen _ _ _ _ p q (Int.le_refl _) valid
    exact ⟨_,_,_,_,_,_,W.interruption region r (fun _ => s)⟩


  apply byContradiction
  intro safe
  apply stop
  refine ⟨big,short,?_⟩
  intro j g r small far read bad
  have c := ordinaryStart a b (show c₀=x+(c₀-x) by omega)
  have := W.tower
  have wide : c₀+threshold S+100*W.Ys≤r := by unfold threshold;omega
  obtain ⟨r',left,m,_,region⟩ := seen (c₀+threshold S) (100*W.Ys) j g
    (by unfold threshold;omega) (by unfold threshold gate;omega)
    (Int.le_refl _) ⟨read.least,fun _ u v => read.word _ u (by omega),
      fun a u v => fresh _ (read.clean a u (by omega))⟩
  have same : r=r' :=
    (read.identity region.spell (by
      have := region.spell.long;have := j.size;omega)).2.2
  subst r'
  exact safe ⟨j,g,_,_,_,_,region,.inr ⟨small,.inr (.inr ⟨c₀,c.1,by omega,bad⟩)⟩⟩

end Circuit
end
end GSH.Terminal

