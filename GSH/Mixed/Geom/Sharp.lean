module

public import GSH.Mixed.Geom.Sparse

@[expose] public section

/-! The 400Q₀ suffix restriction applies to literal overlaps,
even if the larger period has not yet been aligned on one arm. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

variable {a b q : Nat} {f : Line α} {G : Run α} {B : Group α} {P : Pins K}
  {L' : Nat}

theorem Run.Yes.short_overlap (yes : F.Yes R w L) (ok : G.Yes R w L') (diff : F≠G) :
    min F.hi G.hi < max F.lo G.lo + F.q + G.q := by
  apply Nat.lt_of_not_ge
  intro wide
  have eq : F.f=G.f := by
    apply fine_wilf (l:=(max F.lo G.lo:Nat)) (r:=(min F.hi G.hi:Nat))
      yes.support.primitive.1 ok.support.primitive.1
        yes.support.primitive.2.1 ok.support.primitive.2.1 (by omega)
    intro i lo hi
    exact (yes.support.letters _ (by omega) (by omega)).symm.trans
      (ok.support.letters _ (by omega) (by omega))
  have := yes.positive
  exact diff (yes.same ok eq (by omega))

theorem Pins.separate (yes : F.Yes R w L) (ok : G.Yes R w L') (diff : F≠G)
    (strong : P.Strong F a) (small : G.q≤K.Q₀)
    (lo : F.lo≤b) (lo' : G.lo≤b) (hi : a≤F.hi) (hi' : a≤G.hi) :
    a < b+400*K.Q₀ := by
  by_cases tiny : F.q≤K.Q₀
  · have := yes.short_overlap ok diff
    omega
  apply Nat.lt_of_not_ge
  intro early
  apply strong (Nat.lt_of_not_ge tiny)
  rw [←P.period]
  exact ⟨G.q,G.f,ok.support.primitive.1,Int.ofNat_le.mpr small,
    ok.support.primitive.2.1,fun i l r =>
      (yes.support.letters _ (by omega) (by omega)).symm.trans
        (ok.support.letters _ (by omega) (by omega))⟩

theorem Pins.not_aligned (yes : F.Yes R w L) (legal : P.Legal F a)
    (large : K.Q₀<F.q) (aligned : F.Aligned R a) : False := by
  obtain ⟨d,allowed⟩ := legal large
  have above : P.lamp.Q<F.q := by rw [←P.period];omega
  obtain ⟨_,_,_,z,t,seat,_⟩ := P.lamp.permitted yes.support.primitive above allowed
  exact P.lamp.noWest above yes.support.primitive (P.aligned yes aligned)
    (fun _ _ _ => rfl) seat.clear

theorem Pins.no_parallel (yes : F.Yes R w L) (ok : G.Yes R w L')
    (large : K.Q₀<F.q) (aligned : F.Aligned R b)
    (left : F.lo + F.q ≤ b) (past : G.lo+F.q≤b)
    (later : b+5*g.d≤G.hi) (test : P.lamp.virtualPast g.d (line R.letter w) b)
    (live : b≤F.hi) : False := by
  have clear := P.virtual test ok (by omega) later
  exact P.lamp.noWest (by rw [←P.period];omega)
    yes.support.primitive (P.aligned yes aligned)
    (fun i lo hi => (ok.support.letters _ (by omega) (by omega)).symm.trans
      (yes.support.letters _ (by omega) (by omega))) clear

end
end GSH.Mixed.Geom
