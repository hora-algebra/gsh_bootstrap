module

public import GSH.Mixed.Sample

@[expose] public section

/-!
Actual angular values. These regular tests use two successive
signals and hold even when both are arbitrarily far away.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Geom.Tape GSH.Mix.Tiles GSH.Mix.Residues Avoider
open scoped Classical
noncomputable section
variable {α M D V : Type} {d : Nat} {s : GSH.Sites.Scale} {g : RawScale}

universe u
theorem Marked.congr {X : Sort u} {f g : Tape α M D d → Nat → X}
    (h : Marked f) (e : ∀ t i, f t i=g t i) : Marked g := by
  have := funext fun t => funext (e t)
  rw [←this]
  exact h

namespace Sample
variable (P : Tiling s) (S : Sweep α M D d) {o : Tape α M D d → Int}
variable (r : Observable (fun t => o t%P.program.S))

theorem offset : Marked (fun (_ : Tape α M D d) i =>
    ((i:Int)-P.program.lead)%P.program.S) := by
  apply (Marked.position (positive P)).by_equal
  intro _ _ _ _ _ _ e
  exact congr_sub e rfl

include r

theorem read_ref : Marked (fun t i =>
    ref P (o t) (S.future 0 t i) % P.program.S) := by
  apply ((Marked.word r).two
    (S.reader 0 (offset P).right) (fun a b => b.getD a)).congr
  intro t i
  unfold Sweep.read
  cases e : S.future 0 t i with
  | nil => rfl
  | cons z r =>
    have h := (S.mem 0 (t:=t) (x:=i) (z:=z)).mp (by rw [e];simp)
    simp only [List.head?_cons,Option.map_some,Option.getD_some,ref,
      show (z.toNat:Int)=z by omega]

def live (o : Tape α M D d → Int) (t : Tape α M D d) (i : Nat) :=
  sample P i (o t) (S.future P.program.delay.toNat t i)

theorem regular : Marked (live P S o) := by
  have nearby := (Arc.cap (α:=α) (M:=M) (D:=D) (d:=d) s.g).two
    (read_ref P S r).right (fun k m => if k<s.g then some (k,m) else none)
  have labels := S.reader P.program.delay.toNat ((offset P).right.two nearby Prod.mk)
  apply ((Marked.word r).two labels (fun a b => b.getD (a,none))).congr
  intro t i
  unfold live Sweep.read
  cases e : S.future P.program.delay.toNat t i with
  | nil => rfl
  | cons z l =>
    have h := (S.mem _ (t:=t) (x:=i) (z:=z)).mp (by rw [e];simp)
    simp only [List.head?_cons,Option.map_some,Option.getD_some,sample,←S.tail _ e,
      show (z.toNat:Int)=z by omega]
    split <;> split <;> first | omega | rfl | congr 4 <;> omega

omit r
variable (spread : ∀ t x y, x∈S.points t → y∈S.points t → x<y → x+(s.g:Int)≤y)
include spread

theorem ready (t : Tape α M D d) (i : Nat) :
    P.grid (o t) (S.points t) i=display P i (live P S o t i) i := by
  unfold Tiling.grid live
  have h := P.nonnegative
  rw [P.program.right (S.order _)]
  unfold Sweep.future
  rw [Int.toNat_of_nonneg h]
  apply exact_view
  · intro z mem
    have := of_decide_eq_true (List.mem_filter.mp mem).2
    omega
  · apply List.Pairwise.filter
    apply (S.order t).imp_of_mem
    exact fun a b h => spread _ _ _ a b h

include r

theorem scalar : Marked (fun t i => P.scalar (o t) (S.points t) i-i) := by
  apply ((regular P S r).two (Marked.position (positive P)) Prod.mk).by_equal
  intro t i u j _ _ e
  obtain ⟨e,h⟩ := Prod.mk.inj e
  have point := transport P h (live P S o t i) i
  have a : (i:Int)+(j-i)=j := by omega
  rw [a,←ready P S spread, e,←ready P S spread] at point
  have b : P.grid (o u) (S.points u) ((i:Int)+(j-i))=
      (P.grid (o t) (S.points t) i).move (j-i) := by rw [a,point]
  have q := anchor_move P.D (P.N*P.D) b
  rw [a,←P.exact,←P.exact] at q
  omega

omit r spread

theorem ticks_regular (T : Action α M V) (R : Raw α g) (C : Code α M)
    (ha : Listed α) (hm : Listed M)
    (o : Tape α M D g.d → Int) (r : Observable (fun t => o t%P.program.S)) :
    Marked (fun t i =>
      P.scalar (o t) (ticks s C (Tape.observed T R t) (headAt t)) i-i) :=
  scalar P (Sweep.marks T R s C ha hm) r
    (fun t _ _ a b => Sweep.spacing T R s C ha hm t a b)

end Sample
end
end GSH.Mixed.Cold

