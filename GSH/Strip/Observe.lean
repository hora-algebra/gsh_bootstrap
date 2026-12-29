module

public import GSH.Strip.Locate

@[expose] public section

/-! Interpreting a near reading in the literal coordinates,
including the arrival-side convention for stamps. -/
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

def MarkedAt (T : Action A M V) (R : Raw A g) (t : Tape A M Y g.d)
    (i r : Nat) :=
  (Tape.observed T R t r).2≠none ∧ Geom.Unmarked (Tape.observed T R t) i r

theorem MarkedAt.unique (a : MarkedAt T R t i r)
    (b : MarkedAt T R t i j) (l : i≤r) (h : i≤j) : r=j := by
  have : ¬r<j := fun e => a.1 (b.2 _ l e)
  have : ¬j<r := fun e => b.1 (a.2 _ h e)
  omega

theorem seen_at (bound : k≤n) : (pocket F n t i).seen k=Tape.observed T R t (i+k) := by
  simp only [pocket,rawWindow,restrict,ite_eq_left (show -(n:Int)≤k ∧ (k:Int)≤n by omega),
    ←Int.natCast_add,Int.toNat_natCast]

theorem near_iff {l : Fin (len+1)} (wide : len≤n) :
    Near (J.input n cap m t i) l ↔ MarkedAt T R t i (i+l.val) := by
  have kn : l.val≤n := by omega
  unfold Near MarkedAt
  simp only [Reading.input,seen_at kn]
  constructor
  · rintro ⟨e,v⟩
    refine ⟨e,fun z a b => ?_⟩
    have t := v (z-i) (by omega)
    rwa [seen_at (by omega),show i+(z-i)=z by omega] at t
  rintro ⟨e,v⟩
  refine ⟨e,fun z a => ?_⟩
  rw [seen_at (by omega)]
  exact v _ (by omega) (by omega)

theorem near_no (wide : len≤n) (off : Geom.Unmarked (Tape.observed T R t) i (i+len+1)) :
    ∀ l : Fin (len+1), ¬Near (J.input n cap m t i) l :=
  fun _ e => ((near_iff wide).mp e).1 (off _ (by omega) (by omega))

theorem bare_at (wide : k≤n) (live : i+k≤headAt t) :
    (pocket F n t i).bare k=F.seam t (i+k) := by
  rw [pocket_bare _ (by omega) (by omega),←Int.natCast_add,bare,
    ite_eq_left (Int.ofNat_le.mpr live)]
  rfl

end
end GSH.Strip
