module

public import GSH.Pinning.Batch

@[expose] public section

/-!
The stored phase for an inner tag uses the preassigned small
joint modulus. At the two final stages all ordinary levels have
already been constructed. These stages can record the full scalar
through the last ordinary modulus as well.
-/
set_option autoImplicit false
namespace GSH.Pinning
open Scaled Physical Stages FineSignal Coarse
variable {E A : Type} {n k : Nat} {τ : Int} {P : Config E n τ}

theorem Config.late {i : Index n} (g : Parts (n+4)) (h : n+2≤i.val) :
    ((P.seed.root g k).a.lev n).L ∣ P.modulus k i (past g i) := by
  let b := P.seed.preview k i (past g i)
  let a := (P.seed.root g k).a
  have known := P.seed.known g i (show 0<i.val by omega)
  have mem (v : Nat) (e : v<i.val) :
      Seed.lengthsAt i (past g i) v=Seed.lengths g v := by
    have m : v<n+4 := by omega
    simp [Seed.lengthsAt,Seed.lengths,e,m,past]
  have eq (j : Nat) (e : j≤n) : b.w j=a.w j := by
    change (if j=0 then P.seed.D*P.seed.orderAt i (past g i)*
      Seed.lengthsAt i (past g i) 1*P.seed.pad
      else Seed.lengthsAt i (past g i) (position n j))=
      if j=0 then P.seed.D*P.seed.order g*Seed.lengths g 1*P.seed.pad
      else Seed.lengths g (position n j)
    rw [known,mem 1 (by omega),mem (position n j) (by unfold position;grind)]
  have same := (Ordinary.Scale.early eq).2
  rw [modulus,ite_eq_left h]
  change (a.lev n).L ∣ P.Φ*(b.lev n).L
  rw [same]
  exact Int.dvd_mul_left ..

namespace Assembly
variable (B : Assembly P A k) {t : B.T} {z q : Int}

theorem all_small (a : B.sent t z) (p : 0<q) (s : q≤P.Q₀) :
    B.stored t%(q*τ)=z%(q*τ) := by
  rw [a]
  exact Int.emod_emod_of_dvd _ (Int.dvd_trans (P.phases q p s) (Int.dvd_mul_right ..))

theorem all_levels (a : B.sent t z) (h : B.typeOf t=.outer ∨ B.typeOf t=.positive) :
    B.stored t%(B.F.lev n).L=z%(B.F.lev n).L := by
  have p : n+2≤t.1.val := by
    have e : stage (B.typeOf t)=t.1 := recover _ _
    rw [←e]
    rcases h with o|o <;> rw [o] <;> simp [stage,outer,positive]
  rw [a]
  exact Int.emod_emod_of_dvd _ (Config.late (P:=P) (k:=k) B.G.part p)

end Assembly
end GSH.Pinning

