module

public import GSH.Mixed.Handoff
public import GSH.Mixed.Geom.Outputs

@[expose] public section

/-!
Bounded observations at movable letter gaps. An offset is in
letters, not tape symbols. Absolute ends are handled by
clamping when moving a query to the left of the first letter.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold
open Geom Avoider
open scoped Classical
noncomputable section
universe u v w

variable {A : Type} {X : Sort u} {Y : Sort v} {Z : Sort w}

namespace Observable

theorem by_equal {f : List A → X} {g : List A → Y} (p : Observable f)
    (h : ∀ x y, f x=f y → g x=g y) : Observable g := by
  obtain ⟨C,b⟩ := p
  exact ⟨C,fun x y e => h x y (b e)⟩

theorem cap (k : Nat) : Observable (fun x : List A => min k x.length) := by
  have p : Observable (fun x : List A => fun i : Fin (k+1) => i.val≤x.length) :=
    families (Listed.fin _) (fun i => minimum i.val)
  apply p.by_equal
  intro x y e
  have lo := Iff.of_eq (congrFun e ⟨min k x.length,by omega⟩)
  have hi := Iff.of_eq (congrFun e ⟨min k y.length,by omega⟩)
  simp only at lo hi
  omega

end Observable

namespace Bilateral

theorem by_equal {f : List A → List A → X} {g : List A → List A → Y}
    (p : Bilateral f) (h : ∀ a b x y, f a b=f x y → g a b=g x y) :
    Bilateral g := by
  obtain ⟨C,b⟩ := p
  exact ⟨C,fun _ _ _ _ e d => h _ _ _ _ (b e d)⟩

theorem start {f : List A → List A → X} (b : Bilateral f) (x : List A) :
    Observable (f x) := by
  obtain ⟨C,h⟩ := b
  exact ⟨C,fun _ _ e => h rfl e⟩

theorem branch {p : List A → List A → Prop} {f g : List A → List A → X}
    (a : Bilateral p) (b : Bilateral f) (c : Bilateral g) :
    Bilateral (fun x y => if p x y then f x y else g x y) :=
  ((a.two b (fun p f g => if p then f else g)).two c (fun k v => k v))

end Bilateral

variable {α M D : Type} {d : Nat}

def Probe (f : Tape α M D d → Nat → X) :=
  ∀ j : Int, Bilateral (fun x y => f (x++y) (Tape.width x + j).toNat)

namespace Observable

theorem gap_cap (k : Nat) :
    Observable (fun x : Tape α M D d => min k (Tape.letters x).length) :=
  (cap _).via Passes.letters

theorem width_low (k : Int) :
    Observable (fun x : Tape α M D d => Tape.width x < k) := by
  apply (gap_cap (α:=α) (M:=M) (D:=D) (d:=d) k.toNat).by_equal
  intro x y h
  apply propext
  unfold Tape.width
  omega

theorem width_high (k : Int) :
    Observable (fun x : Tape α M D d => Tape.width x ≥ k) := by
  apply (width_low k).map Not |>.iff
  intro x
  omega

end Observable


namespace Probe
variable {f : Tape α M D d → Nat → X}
variable {g : Tape α M D d → Nat → Y}
variable {h : Tape α M D d → Nat → Z}

theorem map (p : Probe f) (k : X → Y) : Probe (fun t n => k (f t n)) :=
  fun j => (p j).map k

theorem two (p : Probe f) (q : Probe g) (k : X → Y → Z) :
    Probe (fun t n => k (f t n) (g t n)) :=
  fun j => (p j).two (q j) k

theorem families {I : Type} {a : Tape α M D d → Nat → I → X}
    (hi : Listed I) (obs : ∀ i, Probe (fun t n => a t n i)) : Probe a :=
  fun j => Bilateral.families hi (fun i => obs i j)

theorem absolute (p : Probe f) (n : Nat) : Observable (fun t => f t n) := by
  simpa only [Tape.width_empty,Int.zero_add,Int.toNat_natCast,List.nil_append] using
    (p n).start []

theorem shift (p : Probe f) (k : Int) :
    Probe (fun t n => f t (n+k).toNat) := by
  intro j
  have test : Bilateral (fun (x _ : Tape α M D d) => Tape.width x ≥ -j) :=
    Bilateral.left (Observable.width_high _)
  have reg := test.branch (p (j+k)) (Bilateral.joined (p.absolute k.toNat))
  have e (x : Tape α M D d) :
      (((Tape.width x+j).toNat : Int)+k).toNat =
      if Tape.width x ≥ -j then (Tape.width x+(j+k)).toNat else k.toNat := by
    split <;> omega
  simp only [e,apply_ite]
  apply reg.by_equal
  intro x y a b h
  split <;> split <;> simp_all

theorem add (p : Probe f) (k : Nat) : Probe (fun t n => f t (n+k)) := by
  simpa only [←Int.natCast_add,Int.toNat_natCast] using p.shift k

theorem sub (p : Probe f) (k : Nat) : Probe (fun t n => f t (n-k)) := by
  have eq (n : Nat) : ((n:Int)+ -(k:Int)).toNat=n-k := by omega
  simpa only [eq] using p.shift (-(k:Int))

theorem minimum (k : Nat) : Probe (fun (_ : Tape α M D d) n => k≤n) := by
  intro j
  apply Bilateral.left
  apply (Observable.width_high (α:=α) (M:=M) (D:=D) (d:=d) ((k:Int)-j)).by_equal
  intro x y e
  have h := Iff.of_eq e
  apply propext
  omega

theorem pos : Probe (fun t : Tape α M D d => fun n => n≤(Tape.letters t).length) := by
  intro j
  apply (Bilateral.right (Observable.width_high j)).by_equal
  intro x y a b e
  have h := Iff.of_eq e
  apply propext
  simp only [Tape.width,Tape.letters_append,List.length_append] at *
  omega

end Probe
end
end GSH.Mixed.Cold
