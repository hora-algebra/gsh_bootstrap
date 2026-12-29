module

public import GSH.Language

@[expose] public section

/-!
A cyclic coordinate distinguishing *all* off-diagonal pairs, with any
prescribed integer tolerance (2.1). The proof uses four argument positions,
but just two pairs of positions can repeat. A radix of 100 suffices at
each refinement step. No prime number estimates or CRT are needed here.
-/

set_option autoImplicit false
namespace GSH

theorem Listed.prod {A B : Type} (h : Listed A) (k : Listed B) : Listed (A × B) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨s,hs⟩ := k
  exact ⟨l.flatMap fun a => s.map (a, ·), fun ⟨a,b⟩ =>
    List.mem_flatMap.mpr ⟨a, hl a, List.mem_map.mpr ⟨b,hs b,rfl⟩⟩⟩

/-- Congruence up to a signed integer error. -/
def Close (N r a b : Int) : Prop :=
  ∃ e : Int, -r ≤ e ∧ e ≤ r ∧ (a + e) % N = b % N

namespace Close

variable {N r a b c k s : Int}

theorem refl (h : 0 ≤ r) : Close N r a a :=
  ⟨0, by omega, h, by simp⟩

theorem symm (h : Close N r a b) : Close N r b a := by
  obtain ⟨e,lo,hi,hm⟩ := h
  refine ⟨-e, by omega, by omega, ?_⟩
  rw [Int.add_emod, ← hm, ← Int.add_emod]
  rw [show a + e + -e = a by omega]

theorem trans (h : Close N r a b) (g : Close N s b c) : Close N (r+s) a c := by
  obtain ⟨e,el,eu,he⟩ := h
  obtain ⟨f,fl,fu,hf⟩ := g
  refine ⟨e+f, by omega, by omega, ?_⟩
  rw [← Int.add_assoc, Int.add_emod, he, ← Int.add_emod]
  exact hf

theorem reduce (h : Close N r a b) (d : k ∣ N) : Close k r a b := by
  obtain ⟨e,el,eu,he⟩ := h
  exact ⟨e,el,eu,by rw [← Int.emod_emod_of_dvd (a+e) d, he, Int.emod_emod_of_dvd _ d]⟩

theorem of_mod (h : Close N r a b) {z w : Int} (e : a % N = z % N)
    (f : b % N = w % N) : Close N r z w := by
  obtain ⟨t,lo,hi,ht⟩ := h
  refine ⟨t,lo,hi,?_⟩
  rw [← f,Int.add_emod,← e,← Int.add_emod,ht]

theorem add_right (h : Close N r a b) (c : Int) : Close N r (a+c) (b+c) := by
  obtain ⟨e,el,eu,he⟩ := h
  refine ⟨e,el,eu,?_⟩
  rw [show a+c+e=a+e+c by omega, Int.add_emod, he, ← Int.add_emod]

theorem excluded (h : Close N r a b) (left : r < a-b) (right : a-b+r < N) : False := by
  obtain ⟨e,le,ue,eq⟩ := h
  have bad := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at bad
  omega

end Close

namespace Cyclic

variable {A : Type}

structure Radix (A : Type) where
  m : Int
  pos : 0 < m
  f : A → Int → Int

variable {r : Int} {P S T : Radix A}

/-- Every value modulo m is obtained from a diagonal using the same
argument on both sides. Arguments in the two sets are otherwise independent. -/
def value (S : Radix A) (a b : A) (x y : Int) : Int :=
  S.f a x + x - S.f b y

structure Refines (S T : Radix A) : Prop where
  dvd : S.m ∣ T.m
  keep : ∀ a x, T.f a x % S.m = S.f a (x % S.m) % S.m

theorem Refines.trans (h : Refines P S) (k : Refines S T) : Refines P T := by
  refine ⟨Int.dvd_trans h.dvd k.dvd, ?_⟩
  intro a x
  rw [← Int.emod_emod_of_dvd (T.f a x) h.dvd, k.keep, Int.emod_emod_of_dvd _ h.dvd,
      h.keep, Int.emod_emod_of_dvd _ h.dvd]

theorem Refines.value_mod (h : Refines S T) (a b : A) (x y : Int) :
    value T a b x y % S.m = value S a b (x % S.m) (y % S.m) % S.m := by
  unfold value
  rw [Int.sub_emod, Int.add_emod, h.keep, h.keep]
  conv => rhs; rw [Int.sub_emod,Int.add_emod,Int.emod_emod]

def up (S : Radix A) (digit : A → Int → Int) : Radix A where
  m := 100 * S.m
  pos := by have := S.pos; omega
  f a x := (S.f a (x % S.m) % S.m) + S.m * digit a x

theorem goesUp (S : Radix A) (g : A → Int → Int) : Refines S (up S g) := by
  refine ⟨Int.dvd_mul_left .., ?_⟩
  intro a x
  simp [up,Int.add_mul_emod_self_left]

abbrev Four (B : Type) := B × B × B × B

abbrev Point := Four Int

def rangeOK (M : Int) (x : Point) : Prop :=
  (0 ≤ x.1 ∧ x.1 < M) ∧ (0 ≤ x.2.1 ∧ x.2.1 < M) ∧
  (0 ≤ x.2.2.1 ∧ x.2.2.1 < M) ∧ (0 ≤ x.2.2.2 ∧ x.2.2.2 < M)

def down (M : Int) (x : Point) : Point :=
  (x.1 % M, x.2.1 % M, x.2.2.1 % M, x.2.2.2 % M)

theorem down_range (S : Radix A) (x : Point) : rangeOK S.m (down S.m x) := by
  have h (z : Int) : 0 ≤ z % S.m ∧ z % S.m < S.m :=
    ⟨Int.emod_nonneg _ (Int.ne_of_gt S.pos), Int.emod_lt_of_pos _ S.pos⟩
  exact ⟨h _, h _, h _, h _⟩

theorem down_two {i j : Int} (h : i ∣ j) (x : Point) : down i (down j x) = down i x := by
  simp [down, Int.emod_emod_of_dvd _ h]

theorem sum_const (l : List A) (n : Nat) :
    (l.map (fun _ => n)).sum = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,Nat.succ_mul,Nat.add_comm]

theorem range_list (M : Int) : ∃ l : List Point, l.length = M.toNat^4 ∧ ∀ x, rangeOK M x → x ∈ l := by
  let R := (List.range M.toNat).map Int.ofNat
  have sub (x : Int) (h : 0 ≤ x ∧ x < M) : x ∈ R :=
    List.mem_map.mpr ⟨x.toNat, List.mem_range.mpr (by omega), Int.toNat_of_nonneg h.1⟩
  let rs := fun a b c d : Int => (a,b,c,d)
  refine ⟨R.flatMap fun a => R.flatMap fun b => R.flatMap fun c => R.map (rs a b c), ?_, ?_⟩
  · simp only [List.length_flatMap,List.length_map,sum_const,R,List.length_range]
    grind
  rintro ⟨a,b,c,d⟩ ⟨ha,hb,hc,hd⟩
  exact List.mem_flatMap.mpr ⟨_, sub a ha,
    List.mem_flatMap.mpr ⟨_, sub b hb, List.mem_flatMap.mpr ⟨_, sub c hc,
    List.mem_map.mpr ⟨_, sub d hd, rfl⟩⟩⟩⟩

/-- The four arguments and the four labels are in edge order a,b,c,d. -/
def clash (S : Radix A) (r : Int) (l : Four A) (x : Point) : Prop :=
  Close S.m r (value S l.1 l.2.1 x.1 x.2.1) (value S l.2.2.1 l.2.2.2 x.2.2.1 x.2.2.2)

theorem project (h : Refines S T) {l : Four A} {x : Point} (k : clash T r l x) :
    clash S r l (down S.m x) := by
  apply (Close.reduce k h.dvd).of_mod <;> apply h.value_mod

theorem Refines.le (h : Refines S T) : S.m ≤ T.m := by
  have p := T.pos
  obtain ⟨k,e⟩ := h.dvd
  have : 1 ≤ k := by
    apply Classical.byContradiction
    intro q
    have hle := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt S.pos) (show k ≤ 0 by omega)
    omega
  have hle := Int.mul_le_mul_of_nonneg_left this (Int.le_of_lt S.pos)
  omega

/-- Append one or more digits for each of a finite list of requirements. -/
theorem refineAll {B : Type} (P : Radix A) (G : Radix A → B → Prop)
    (extend : ∀ {S T : Radix A}, Refines P S → Refines S T → ∀ i, G S i → G T i)
    (make : ∀ (S : Radix A), Refines P S → ∀ i, ∃ T, Refines S T ∧ T.m = 100*S.m ∧ G T i)
    (l : List B) : ∃ T, Refines P T ∧ T.m = 100^(l.length+1) * P.m ∧ ∀ i ∈ l, G T i := by
  induction l with
  | nil =>
    exact ⟨_,goesUp P (fun _ _ => 0),by simp [up],by simp⟩
  | cons i l ih =>
    obtain ⟨S,hs,ms,hg⟩ := ih
    obtain ⟨T,ht,mt,hi⟩ := make S hs i
    refine ⟨T,hs.trans ht,?_,?_⟩
    · rw [mt,ms,List.length_cons,Int.pow_succ]
      grind
    intro j k
    rcases List.mem_cons.mp k with rfl | eq
    · exact hi
    · exact extend hs ht j (hg _ eq)

theorem lowPart (S : Radix A) (a : A) (x : Int) :
    0 ≤ S.f a (x % S.m) % S.m ∧ S.f a (x % S.m) % S.m < S.m :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt S.pos),Int.emod_lt_of_pos _ S.pos⟩

theorem lowArg (S : Radix A) (x : Int) :
    0 ≤ x - S.m*(x/S.m) ∧ x - S.m*(x/S.m) < S.m := by
  have e := Int.emod_add_mul_ediv x S.m
  have := Int.emod_nonneg x (Int.ne_of_gt S.pos)
  have := Int.emod_lt_of_pos x S.pos
  omega

theorem largeEnough (S : Radix A) (g : A → Int → Int) {u v : Int}
    (hr : r < S.m) (h₁ : 20*S.m < u-v) (h₂ : u-v < 80*S.m) :
    ¬ Close (up S g).m r u v :=
  fun k => k.excluded (by omega) (by simp only [up]; omega)

/-- Repeated positive terms and repeated negative terms are the only
possible collisions of argument pairs once sources and targets differ. -/
def Guard (M : Int) (l : Four A) (i x : Point) : Prop :=
  down M x = i ∧
  (l.1 = l.2.2.2 → i.1 = i.2.2.2 → x.1 = x.2.2.2) ∧
  (l.2.2.1 = l.2.1 → i.2.2.1 = i.2.1 → x.2.2.1 = x.2.1)

def secured (P : Radix A) (r : Int) (l : Four A) (S : Radix A) (i : Point) : Prop :=
  ∀ x, rangeOK S.m x → Guard P.m l i x → ¬ clash S r l x

theorem keep_security (h : Refines P S) (k : Refines S T)
    (l : Four A) (i : Point) (g : secured P r l S i) : secured P r l T i := by
  rintro x _ ⟨down_eq, h1, h2⟩ cl
  exact g _ (down_range S _) ⟨(down_two h.dvd x).trans down_eq,
    fun ha hb => congrArg (· % S.m) (h1 ha hb),
    fun ha hb => congrArg (· % S.m) (h2 ha hb)⟩ (project k cl)

/-- For a prescribed projected pair (a,u),(d,v), add two high digits
contributing 2D, with an error of at most one unit from halving. -/
def pairDigit [DecidableEq A] (S : Radix A) (M D : Int) (a d : A) (u v : Int)
    (b : A) (x : Int) : Int :=
  if b = a ∧ x % M = u then
    if a = d ∧ u = v then D - (x / S.m)/2 else D - x / S.m
  else D

theorem pair_estimate [DecidableEq A] (S : Radix A) (g : A → Int → Int)
    {M D : Int} {a d : A} {u v x t : Int}
    (hx : x % M = u) (ht : t % M = v) (he : a = d → u = v → x = t)
    (gx : g a x = pairDigit S M D a d u v a x)
    (gt : g d t = pairDigit S M D a d u v d t) :
    0 ≤ (up S g).f a x + x + (up S g).f d t - 2 * S.m * D ∧
    (up S g).f a x + x + (up S g).f d t - 2 * S.m * D < 4*S.m := by
  have h1 := lowPart S a x
  have h2 := lowPart S d t
  have h3 := lowArg S x
  simp only [up, gx, gt, pairDigit, hx, ht]
  by_cases e : a = d ∧ u = v
  · obtain ⟨ea, eu⟩ := e
    have eq := he ea eu
    have cur := Int.mul_le_mul_of_nonneg_left
      (show 2 * (x / S.m / 2) ≤ x / S.m by omega) (Int.le_of_lt S.pos)
    have cur' := Int.mul_le_mul_of_nonneg_left
      (show x / S.m ≤ 2 * (x / S.m / 2)+1 by omega) (Int.le_of_lt S.pos)
    simp only [← ea, ← eu, ← eq, true_and, ↓reduceIte]
    grind
  · have no : ¬(d = a ∧ v = u) := fun h => e ⟨h.1.symm,h.2.symm⟩
    simp only [e,no,true_and,↓reduceIte]
    grind

def NoClash (S : Radix A) (r : Int) (l : Four A) : Prop :=
  ∀ x, rangeOK S.m x → ¬ clash S r l x

theorem preserve (h : Refines S T) (l : Four A) (g : NoClash S r l) :
    NoClash T r l :=
  fun _ _ e => g _ (down_range S _) (project h e)

theorem secure_one [DecidableEq A] (P S : Radix A) (hr : r < S.m)
    {a b c d : A} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbd : b ≠ d)
    (i : Point) : ∃ T, Refines S T ∧ T.m = 100*S.m ∧ secured P r (a,b,c,d) T i := by
  obtain ⟨i,j,k,l⟩ := i
  let pos := pairDigit S P.m 25 a d i l
  let neg := pairDigit S P.m 0 c b k j
  let g := fun j x => if j = a ∨ j = d then pos j x else neg j x
  refine ⟨up S g, goesUp S g, rfl, ?_⟩
  rintro ⟨x,y,z,t⟩ _ ⟨gi,he,hf⟩ cl
  simp only [down,Prod.mk.injEq] at gi
  have ep := pair_estimate S g (D:=25) (a:=a) (d:=d) gi.1 gi.2.2.2 he
    (by simp [g,pos]) (by simp [g,pos])
  have en := pair_estimate S g (D:=0) (a:=c) (d:=b) gi.2.2.1 gi.2.1 hf
    (by simp [g,neg,hac.symm,hcd]) (by simp [g,neg,hab.symm,hbd])
  apply largeEnough S g hr _ _ cl <;> simp only [value] <;> grind

def level [DecidableEq A] (l : Four A) (x : Point) : Nat :=
  (if l.1 = l.2.2.2 ∧ x.1 = x.2.2.2 then 0 else 1) +
  (if l.2.2.1 = l.2.1 ∧ x.2.2.1 = x.2.1 then 0 else 1)

theorem drops [DecidableEq A] (M : Int) (l : Four A) (x : Point)
    (e : ¬ Guard M l (down M x) x) : level l (down M x) < level l x := by
  have t {u v : Int} : u = v → u % M = v % M := fun h => h ▸ rfl
  have u := t (u:=x.1) (v:=x.2.2.2)
  have v := t (u:=x.2.2.1) (v:=x.2.1)
  simp only [level,Guard,down] at *
  grind

private theorem common_source [DecidableEq A] (P : Radix A) (hr : r < P.m)
    {a b d : A} (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ T, Refines P T ∧ T.m = 100*P.m ∧ NoClash T r (a,b,a,d) := by
  let g := fun j x => if j = a then -(x/P.m) else if j = d then (50:Int) else 0
  refine ⟨up P g, goesUp P g, rfl, ?_⟩
  rintro ⟨x,y,z,t⟩ _ k
  have h1 := lowPart P a x
  have h2 := lowPart P b y
  have h3 := lowPart P a z
  have h4 := lowPart P d t
  have hx := lowArg P x
  have hz := lowArg P z
  apply largeEnough P g hr _ _ k <;>
    simp only [value,up,g,hab.symm,had.symm,hbd,↓reduceIte] <;> grind

private theorem common_target [DecidableEq A] (P : Radix A) (hr : r < P.m)
    {a b c : A} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c) :
    ∃ T, Refines P T ∧ T.m = 100*P.m ∧ NoClash T r (a,b,c,b) := by
  let g := fun j x => if j = a then 50 - x/P.m else if j = c then -(x/P.m) else 0
  refine ⟨up P g, goesUp P g, rfl, ?_⟩
  rintro ⟨x,y,z,t⟩ _ k
  have h1 := lowPart P a x
  have h2 := lowPart P b y
  have h3 := lowPart P c z
  have h4 := lowPart P b t
  have hx := lowArg P x
  have hz := lowArg P z
  apply largeEnough P g hr _ _ k <;>
    simp only [value,up,g,hab.symm,hcb.symm,hac.symm,↓reduceIte] <;> grind

def needed (l : Four A) : Prop :=
  l.1 ≠ l.2.1 ∧ l.2.2.1 ≠ l.2.2.2 ∧
    (l.1, l.2.1) ≠ (l.2.2.1,l.2.2.2)

def lock (P : Radix A) (r : Int) (S : Radix A) (i : Four A × Point) : Prop :=
  needed i.1 → secured P r i.1 S i.2

theorem solve_request (P S : Radix A) (hr : r < S.m) (w : Four A × Point) :
    ∃ T, Refines S T ∧ T.m = 100*S.m ∧ lock P r T w := by
  classical
  obtain ⟨⟨a,b,c,d⟩,i⟩ := w
  by_cases h : needed (a,b,c,d)
  · obtain ⟨hab,hcd,ne⟩ := h
    suffices g : ∃ T, Refines S T ∧ T.m = 100*S.m ∧ secured P r (a,b,c,d) T i by
      obtain ⟨T,k,m,e⟩ := g
      exact ⟨T,k,m,fun _ => e⟩
    change a ≠ b at hab
    change c ≠ d at hcd
    change (a,b) ≠ (c,d) at ne
    by_cases e : a = c
    · subst c
      obtain ⟨T,k,m,p⟩ := common_source S hr hab hcd (fun he => ne (by rw [he]))
      exact ⟨T,k,m,fun x hx _ => p x hx⟩
    by_cases f : b = d
    · subst d
      obtain ⟨T,k,m,p⟩ := common_target S hr hab hcd e
      exact ⟨T,k,m,fun x hx _ => p x hx⟩
    exact secure_one P S hr hab hcd e f i
  exact ⟨_,goesUp S (fun _ _ => 0),rfl,fun k => False.elim (h k)⟩

/-- One sweep uses exactly one base-100 digit per combination of four
labels and four old arguments, plus one initialization digit. -/
theorem sweep (ls : List (Four A)) (hl : ∀ l, l ∈ ls) (P : Radix A) (hr : r < P.m) :
    ∃ S, Refines P S ∧ S.m = 100^(ls.length * P.m.toNat^4 + 1) * P.m ∧
      ∀ l, needed l → ∀ x, rangeOK S.m x → clash S r l x →
        ¬ Guard P.m l (down P.m x) x := by
  obtain ⟨xs,xl,hx⟩ := range_list P.m
  let cli := ls.flatMap fun l => xs.map (l, ·)
  have clen : cli.length = ls.length * P.m.toNat^4 := by
    simp only [cli,List.length_flatMap,List.length_map,sum_const,xl]
  obtain ⟨S,hp,ms,hs⟩ := refineAll P (lock P r)
    (fun h k i v n => keep_security h k i.1 i.2 (v n))
    (fun S h => solve_request P S (Int.lt_of_lt_of_le hr h.le)) cli
  rw [clen] at ms
  refine ⟨S,hp,ms,?_⟩
  intro l h x u v k
  have hv : (l, down P.m x) ∈ cli :=
    List.mem_flatMap.mpr ⟨l,hl l,List.mem_map.mpr ⟨_,hx _ (down_range P _),rfl⟩⟩
  exact hs _ hv h x u k v

def enlarge (n : Nat) (k : Int) : Int := 100^(n^4 * k.toNat^4 + 1) * k

theorem radix_exists {ls : List A} (enum : ∀ a, a ∈ ls) (r : Int) (hr : 0 ≤ r) :
    ∃ P : Radix A, r < P.m ∧
      P.m = (enlarge ls.length) ((enlarge ls.length) ((enlarge ls.length) (r+1))) ∧
      ∀ l, needed l → NoClash P r l := by
  classical
  let P : Radix A := ⟨r+1, by omega, fun _ _ => 0⟩
  let ps := ls.flatMap (fun a => ls.flatMap (fun b => ls.flatMap
    (fun c => ls.map (fun d => (a,b,c,d)))))
  have hp : ∀ l, l ∈ ps := by
    rintro ⟨a,b,c,d⟩
    exact List.mem_flatMap.mpr ⟨_,enum a,List.mem_flatMap.mpr ⟨_,enum b,
      List.mem_flatMap.mpr ⟨_,enum c,List.mem_map.mpr ⟨_,enum d,rfl⟩⟩⟩⟩
  have plen : ps.length = ls.length^4 := by
    simp only [ps,List.length_flatMap,List.length_map,sum_const]
    grind
  have big : r < P.m := by simp only [P]; omega
  obtain ⟨S,h,ms,hs⟩ := sweep ps hp P big
  obtain ⟨T,k,mt,ht⟩ := sweep ps hp S (Int.lt_of_lt_of_le big h.le)
  obtain ⟨U,m,mu,hu⟩ := sweep ps hp T (Int.lt_of_lt_of_le big (h.trans k).le)
  refine ⟨U, Int.lt_of_lt_of_le big ((h.trans k).trans m).le, ?_, ?_⟩
  · rw [mu,mt,ms,plen]
    rfl
  intro l hl x hx ex
  have e₁ := drops _ _ _ (hu l hl x hx ex)
  have e₂ := drops _ _ _ (ht l hl _ (down_range T x) (project m ex))
  have e₃ := drops _ _ _ (hs l hl _ (down_range S _) (project k (project m ex)))
  have e₄ : level l x ≤ 2 := by
    unfold level
    split <;> split <;> decide
  omega

/-- A cyclic group with a full diagonal sumset for every label. The
off-diagonal sumsets for different ordered pairs have distance > 2δ. -/
structure Separated (A : Type) (δ : Int) where
  m : Int
  big : 2*δ < m
  left : A → Int → Prop
  right : A → Int → Prop
  full : ∀ a y, ∃ x, 0 ≤ x ∧ x < m ∧ left a x ∧ right a (y-x)
  sep : ∀ a b c d x y z t, a ≠ b → c ≠ d →
    left a x → right b y → left c z → right d t →
    Close m (2*δ) (x+y) (z+t) → (a,b) = (c,d)

theorem separated_exists (enum : Listed A) (δ : Int) (hδ : 0 ≤ δ) :
    Nonempty (Separated A δ) := by
  obtain ⟨_,le⟩ := enum
  obtain ⟨S,hr,_,h⟩ := radix_exists le (2*δ) (by omega)
  let L (a : A) (v : Int) := ∃ x, 0 ≤ x ∧ x < S.m ∧ v % S.m = (S.f a x + x) % S.m
  let R (a : A) (v : Int) := ∃ x, 0 ≤ x ∧ x < S.m ∧ v % S.m = (-S.f a x) % S.m
  have low (z : Int) := Int.emod_nonneg z (Int.ne_of_gt S.pos)
  have high (z : Int) := Int.emod_lt_of_pos z S.pos
  refine ⟨S.m,hr,L,R,?_,?_⟩
  · intro a y
    let u := y % S.m
    let x := S.f a u + u
    refine ⟨x % S.m,low _,high _,⟨u,low _,high _,Int.emod_emod ..⟩,
      ⟨u,low _,high _,?_⟩⟩
    rw [Int.sub_emod,Int.emod_emod,← show u % S.m = y % S.m from Int.emod_emod ..,
      ← Int.sub_emod]
    have eq : u - x = -S.f a u := by unfold x; omega
    rw [eq]
  · rintro a b c d x y z t hab hcd ⟨i,ii,ib,ix⟩ ⟨j,ji,jb,jy⟩ ⟨k,ki,kb,kz⟩
      ⟨o,oi,ob,ot⟩ dist
    apply Classical.byContradiction
    intro ne
    have bad := h (a,b,c,d) ⟨hab,hcd,ne⟩ (i,j,k,o) ⟨⟨ii,ib⟩,⟨ji,jb⟩,⟨ki,kb⟩,oi,ob⟩
    have e₁ : (x+y) % S.m = value S a b i j % S.m := by
      rw [Int.add_emod,ix,jy,← Int.add_emod]
      rfl
    have e₂ : (z+t) % S.m = value S c d k o % S.m := by
      rw [Int.add_emod,kz,ot,← Int.add_emod]
      rfl
    exact bad (dist.of_mod e₁ e₂)

variable {δ : Int}

def reported (D : Separated A δ) (v : Int) (p : A × A) : Prop :=
  p.1 ≠ p.2 ∧ ∃ x y, D.left p.1 x ∧ D.right p.2 y ∧ Close D.m δ (x+y) v

theorem reported.unique {D : Separated A δ} {v : Int} {p q : A × A}
    (g : reported D v p) (h : reported D v q) : p = q := by
  obtain ⟨hp,x,y,l,r,a⟩ := g
  obtain ⟨hq,z,t,u,s,b⟩ := h
  exact D.sep p.1 p.2 q.1 q.2 x y z t hp hq l r u s
    (by rw [show 2*δ=δ+δ by omega]; exact a.trans b.symm)

open Classical in
noncomputable def readRaw (D : Separated A δ) (v : Int) : Option (A × A) :=
  if h : ∃ p, reported D v p then some h.choose else none

noncomputable def read (D : Separated A δ) (v : Int) : Option (A × A) :=
  readRaw D (v % D.m)

theorem read_emod (D : Separated A δ) (v : Int) : read D (v % D.m) = read D v := by
  unfold read
  simp only [Int.emod_emod]

theorem read_cross (D : Separated A δ) {v x y : Int} {a b : A}
    (ne : a ≠ b) (l : D.left a x) (r : D.right b y) (c : Close D.m δ (x+y) v) :
    read D v = some (a,b) := by
  have k : reported D (v % D.m) (a,b) :=
    ⟨ne,x,y,l,r,c.of_mod rfl (Int.emod_emod ..).symm⟩
  unfold read readRaw
  split
  next h => rw [h.choose_spec.unique k]
  next h => exact False.elim (h ⟨_,k⟩)

end Cyclic
end GSH
