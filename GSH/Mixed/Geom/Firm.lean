module

public import GSH.Mixed.Geom.TrialLow

@[expose] public section

/-! A strict pair of future supports. Each of the two
previews consists entirely of further strict supports. -/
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


structure Firm (K : Control R) (w w' : Word α) (a b : Nat) (F G : Run α) : Prop where
  slide : Slide R w w' a b
  pair : Twin a b F G
  ok : F.Yes R w (2*K.pre)
  strict : a<F.lo

namespace Firm
variable (d₀ : Firm K w w' a b F G)
include d₀

theorem good : G.Yes R w' (2*K.pre) := d₀.slide.move d₀.pair d₀.ok d₀.strict

theorem later : b<G.lo := by have := d₀.strict;have := d₀.pair.left;omega

theorem symm : Firm K w' w b a G F :=
  ⟨d₀.slide.symm,d₀.pair.symm,d₀.good,d₀.later⟩

theorem start : F.start R+b=G.start R+a := d₀.pair.starts d₀.slide.cov d₀.ok
theorem stop : F.stop R+b=G.stop R+a := d₀.pair.stop d₀.slide.cov d₀.ok
theorem period : F.q=G.q := d₀.pair.period
theorem count : F.count R=G.count R := d₀.pair.count d₀.slide.cov d₀.ok
theorem phase : F.phase R=G.phase R := d₀.pair.letters d₀.slide.cov d₀.ok
theorem pos (i : Nat) : F.pos R i+b=G.pos R i+a := d₀.pair.pos d₀.slide.cov d₀.ok i

theorem sees (hit : F.Sees R w H) : ∃ X, Twin a b H X ∧ G.Sees R w' X := by
  have := K.wide
  have := d₀.strict
  have prior : F.lo<H.lo := Run.Sees.earlier d₀.ok (by omega) hit
  obtain ⟨X,pair,yes,_⟩ := d₀.slide.moves hit.2.1 (by omega)
  have := d₀.pair.left
  have := pair.left
  have := hit.2.2
  have := pair.starts d₀.slide.cov hit.2.1
  have := d₀.stop
  exact ⟨X,pair,fun h => by subst X;omega,yes,by omega,by omega⟩

theorem target : F.target R w+b=G.target R w'+a := by
  cases e : F.preview R w with
  | some H =>
    have h := Run.preview_some.mp e
    obtain ⟨X,pair,t⟩ := d₀.sees h
    rw [h.target_eq,t.target_eq,pair.starts d₀.slide.cov h.2.1]
  | none =>
    cases f : G.preview R w' with
    | some H =>
      obtain ⟨_,_,hit⟩ := d₀.symm.sees (Run.preview_some.mp f)
      rw [Run.preview_some.mpr hit] at e
      contradiction
    | none => simpa [Run.target,e,f] using d₀.stop

theorem short : F.short R w=G.short R w' := by
  have := d₀.target
  have := d₀.start
  unfold Run.short
  rw [d₀.period,show F.target R w-F.start R=G.target R w'-G.start R by omega]

theorem long (hit : F.Long w K i) : G.Long w' K i := by
  obtain ⟨H,h,size,fit,j,bound,eq⟩ := hit
  obtain ⟨X,pair,seen⟩ := d₀.sees h
  have count := pair.count d₀.slide.cov h.2.1
  have := d₀.count
  have := d₀.pos i
  have := pair.pos d₀.slide.cov h.2.1 j
  exact ⟨X,seen,by omega,by omega,j,by omega,by omega⟩

theorem anchor : F.anchor w K=G.anchor w' K := by
  have := K.wide
  have := g.positive
  rcases F.anchor_cases w K with none|hit
  · rcases G.anchor_cases w' K with same|through
    · exact none.trans (d₀.count.trans same.symm)
    exact Run.Long.anchor_eq d₀.ok (by omega) (d₀.symm.long through)
  exact (Run.Long.anchor_eq d₀.good (by omega) (d₀.long hit)).symm

end Firm
end
end GSH.Mixed.Geom
