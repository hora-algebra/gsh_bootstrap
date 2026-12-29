module

public import GSH.Mixed.Geom.PowerBound

@[expose] public section

/-! A common literal prefix with an explicitly long final section.
It is closed under replacing any earlier epoch prefix by a common tape,
including a chosen administrative history. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l m r : List (Run α)} {y : Run α → Prior → D}
  {U Z : Panel K w T t} {a b c n n₂ : Nat}
  {B Q X : Group α} {q : List (Group α)}

variable {G H : Run α} {d k : Nat} {w' w'' : Word α} {y' : Run α → Prior → D}
variable {P : Pins K} {e : Nat} {l' r' : List (Run α)}

variable {p' : Prior} {F' G' : Run α} {t' : Tape α M D g.d}
  {A' : Timeline T R s C L D} {U' : Panel K w' T t'} {z' : Nat}

open GSH.Mix.Runs GSH.Recall GSH.Mixed.Cold
variable {u v u' v' : Tape α M D g.d} {h cost center source : Nat}
  {W : Almanac T R s C L D}


structure Protected (R : Raw α g) (t u : Tape α M D g.d) (a n : Nat) : Prop where
  past : SamePast t u (a+n)
  power : PowerBound R t a (a+n)

namespace Protected

theorem shorter (h : Protected R t u a n) (le : k≤n) :
    Protected R t u a k :=
  ⟨h.past.shorter (by omega),h.power.sub (Nat.le_refl _) (by omega)⟩

theorem prepend (h : Protected R t u a n) (v : Tape α M D g.d) :
    Protected R (v++t) (v++u) (headAt v+a) n := by
  refine ⟨?_,by simpa only [Nat.add_assoc] using h.power.prepend v⟩
  obtain ⟨l,p,q,rfl,rfl,le⟩ := h.past
  exact ⟨v++l,p,q,(List.append_assoc ..).symm,(List.append_assoc ..).symm,by
    rw [letters_append,List.length_append];unfold headAt;omega⟩

theorem strip (h : Protected R (v++t) (v++u) a n) (low : headAt v≤a) :
    Protected R t u (a-headAt v) n := by
  refine ⟨?_,?_⟩
  · obtain ⟨l,p,q,eq,eq',le⟩ := h.past
    change a+n≤headAt l at le
    rcases List.append_eq_append_iff.mp eq with ⟨r,rfl,rfl⟩|⟨r,rfl,rfl⟩
    · rw [List.append_assoc] at eq'
      have same := List.append_cancel_left eq'
      rw [head_advance] at le
      exact ⟨r,p,q,rfl,same,by change a-headAt v+n≤headAt r;omega⟩
    rw [head_advance] at low
    exact ⟨[],t,u,rfl,rfl,by simp;omega⟩
  rw [show a-headAt v+n=a+n-headAt v by omega]
  exact h.power.strip low

theorem epoch (h : Protected R (v++t) (v++u) a n) (low : headAt v≤a)
    (w : Tape α M D g.d) :
    Protected R (w++t) (w++u) (headAt w+(a-headAt v)) n := (h.strip low).prepend w

theorem segment (h : Protected R t u a n) :
    ((cutSeal t).1=(cutSeal u).1 ∧ Through (cutSeal t).1) ∨
    Protected R (cutSeal t).1 (cutSeal u).1 a n := by
  obtain ⟨l,p,q,e₁,e₂,le⟩ := h.past
  subst t u
  rcases through_or_clear l with done|empty
  · left
    have first (p : Tape α M D g.d) : (cutSeal (l++p)).1=(cutSeal l).1 := by
      conv => lhs;rw [←combined l,List.append_assoc,done.split]
    rw [first,first]
    exact ⟨rfl,done⟩
  right
  have full : (cutSeal (l++p)).1++(cutSeal (l++p)).2=l++p := combined _
  have live : a+n≤headAt (cutSeal (l++p)).1 := by
    rw [clear empty]
    dsimp only
    rw [head_advance]
    change a+n≤headAt l at le
    omega
  refine ⟨?_,?_⟩
  · rw [clear empty,clear empty]
    exact ⟨l,_,_,rfl,rfl,le⟩
  exact PowerBound.first (v:=(cutSeal (l++p)).2) (by rw [full];exact h.power) live

end Protected
end
end GSH.Mixed.Geom
