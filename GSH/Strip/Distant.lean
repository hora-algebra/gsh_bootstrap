module

public import GSH.Strip.Observe

@[expose] public section

/-! Distant readings in the literal coordinates. Positive
movement need not be known to the mathematical rule. -/
set_option autoImplicit false
namespace GSH.Strip
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall
open scoped Classical
noncomputable section
variable {A M V Y H E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j q r k z n : Nat} {F : Almanac T R s C L Y}
    {K : Dispatch.Service T p} {P : Pinning.Config E K.n K.τ}
    {S : Dispatch.Station K P} {t u : Tape A M Y g.d}
    {x y e : Int}
open Dispatch Mix.Residues
variable {step m w α β u₁ u₂ : Int} {a a' c c' : S.tag}
open Mix.Tiles Survey
variable {h : H} {f : High.Line A} {z₀ u₀ s₀ : Int}
variable {X : Type} {b len cap : Nat} {J : Survey.Reading F X}
    {v : Input A M X s g}
variable {y₀ : Seed s g}

structure Distant (F : Almanac T R s C L Y) (t : Tape A M Y g.d)
    (i b q r : Nat) (step : Int) : Prop where
  dep : Departure T R t i b q r
  mark : (Tape.observed T R t r).2≠none
  legal : ¬blocked F t r
  wide : step≤2*((r:Int)-i)

theorem Distant.first (d : Distant F t i b q r step) :
    MarkedAt T R t (i+b) r := ⟨d.mark,d.dep.unmarked⟩

theorem Distant.unique {q' : Nat} (d : Distant F t i b q r step)
    (d' : Distant F t i b q' j step) : r=j :=
  d.first.unique d'.first (by have := d.dep.size;omega) (by have := d'.dep.size;omega)

theorem far_found (large : step≤2*(cap:Int)) (b₁ : y₀.1.val=b)
    (v : Distant F t i b (y₀.2.val+1) r step) :
    Far step b (J.input n cap m t i) y₀ (((r:Int)-i)%m) (F.seam t r) := by
  subst b
  have known := v.dep.size
  refine ⟨rfl,_,pocket F n t r,J.found n cap m v.dep,?_,?_,?_,?_,?_⟩
  · exact ite_eq_right v.legal
  · simp only [Reading.item]; have := v.wide;omega
  · simpa only [Reading.item,rawWindow,restrict,Int.add_zero,Int.toNat_natCast,ite_self] using v.mark
  · simp only [Reading.item,Int.ofNat_sub (show i≤r by omega)]
  rw [pocket_bare _ (by omega) (by omega),Int.add_zero,bare,
    ite_eq_left (Int.ofNat_le.mpr v.dep.last)]
  rfl

theorem far_true (v : Far step b (J.input n cap m t i) y₀ α β) :
    ∃ r, Distant F t i b (y₀.2.val+1) r step ∧ y₀.1.val=b ∧
    α=((r:Int)-i)%m ∧ β=F.seam t r := by
  obtain ⟨rfl,y,a,one,two,wide,mark,rfl,rfl⟩ := v
  obtain ⟨r,h,rfl⟩ := (J.read n cap m).mp one
  have := h.size
  change Survey.allowed F n t r=some a at two
  unfold Survey.allowed at two
  split at two
  · contradiction
  next clear =>
    cases Option.some.inj two
    refine ⟨r,⟨h,?_,clear,?_⟩,rfl,?_,?_⟩
    · simpa only [Reading.item,rawWindow,restrict,Int.add_zero,Int.toNat_natCast,ite_self] using mark
    · simp only [Reading.item] at wide;omega
    · simp only [Reading.item,Int.ofNat_sub (show i≤r by omega)]
    rw [pocket_bare _ (by omega) (by omega),Int.add_zero,bare,
      ite_eq_left (Int.ofNat_le.mpr h.last)]
    rfl

end
end GSH.Strip
