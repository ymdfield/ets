# ets

`ets` は、基盤言語に API を加えたときの型安全性、仕様への適合性、純粋性の保存を Lean で研究するプロジェクトです。汎用ライブラリ `ExtensibleTypeSystem`（ETS）と、それを使って定義した言語・API・証明を一つの Lean パッケージに収めています。

基盤言語は拡張の受け入れ方を定めます。利用者が API を選んで言語を組み立てると、ETS の定義から、その言語について証明すべき進行性・型保存・健全性の命題が決まります。証明をどう合成するかは基盤言語ごとに異なります。

## 使い方

このディレクトリで `lake build` を実行してください。`lake test` は束縛下の代入、基盤と拡張をまたぐ導出、API の合成と三つの保証を検査します。各例は単独のファイルに保存し、`lake env lean ファイル名.lean` で検査できます。

| `import` するモジュール | 用途 |
|---|---|
| `ExtensibleTypeSystem.Core` | 帰納的構造、簡約、言語、進行性・型保存・健全性 |
| `ExtensibleTypeSystem` | コアに加えて、規則の記法、束縛、代入、言語と証明の合成 |
| `ExtensibleTypeSystem.Commands` | 定義の表示と証明の検査 |
| `ExtensibleTypeSystem.Libraries.Noninterference` | 評価文脈の内側の区間を、歩数と観測記録を保って取り出す `Dynamics.Segment.context_iff` |
| `ExtensibleTypeSystem.Libraries.Simulation` | 発行済みの番号を対応付けた二つの評価の間で、収束の保存・反映を示す `Fresh.Simulation.forward`、`Fresh.Simulation.backward` |
| `Languages` | STLC、System F、System FC、カウンターの定義と証明、各 API の定義 |
| `Languages.SystemF.Composition` | 名前呼びの System F に `fix`、ST・STRef を加えた言語 |
| `Languages.SystemF.Safety.Store` | ST の実行前後のストア型と、型消去後の安全性に関する命題 |
| `Languages.SystemF.Safety.Progress` | 型安全性と参照の隔離（定理1） |
| `Languages.SystemF.LocalState.Laws` | 非干渉と局所計算の等式（定理2） |
| `Languages.SystemF.Backtranslation.Adequacy` | 正格更新を除いた定理3・系4 |
| `Languages.SystemF.Counterexample.Definability` | 正格更新を許した場合の定理3・系4の反例 |
| `Languages.SystemFC.System` | 拡張のない System FC と保証の前提 |
| `Languages.SystemFC.Safety` | 拡張のない System FC の型保存、整合性、進行性、健全性の証明 |
| `Languages.SystemFC.Composition` | ST・STRef、限定継続を加えた言語族 |
| `Languages.SystemFC.LocalState.Safety` | System FC + ST の型安全性と領域隔離（定理1） |
| `Languages.SystemFC.LocalState.Equivalence` | System FC + ST の非干渉と局所計算の等式（定理2） |
| `Languages.SystemFC.Consistency`、`Languages.SystemFC.Erasure` | System FC の整合性、型書換え、型消去 |

## 合成した言語の検査

カウンターの例では、`n : b` は `n ≤ b` を意味します。基盤の一歩は正の整数を一つ減らします。`Reset` は `4 → 0` を、`Pause` は `2 → 2` を追加します。`Pause` は依存先の `Reset` を含みます。カウンターの合成演算 `⊞` は、開始値の列と遷移表が同じ成分を最初の一つだけ残します。

```lean
import Languages
import ExtensibleTypeSystem.Commands
open ETS Languages.Counter

abbrev demo := counter (Pause ⊞ Reset)
example : demo = counter [Reset.extension, Pause.extension] := rfl
example : Soundness demo := WithPause.soundness
example : demo.dyn.Step () 5 1 := resetUnder

#print Pause
#print_language WithPause
#check_language WithPause
#check_language Languages.STLC.Base
#check_language Languages.SystemF.Base
```

`resetUnder` は、フレームが `4 → 0` の両辺に一を加えて `5 → 1` を得る例です。`Pause` による自己遷移が示すように、健全性から停止性は従いません。

`#check_language L` は次の三定理の型を照合し、公理依存を検査します。許可する公理は `propext`、`Classical.choice`、`Quot.sound` です。検査コマンドを読み込まなくても、各命題と定理は通常の Lean 式として参照できます。

| 定理 | 命題 | 保証の範囲 |
|---|---|---|
| `L.progress` | `ETS.Progress L` | 開始判断で型の付く構成は、終了形であるか一歩進む |
| `L.preservation` | `ETS.Preservation L` | 全評価判断で一歩の前後に同じ仕様が成立する |
| `L.soundness` | `ETS.Soundness L` | 開始判断で型の付く構成から有限回の遷移で到達した構成は、同じ仕様を満たし、終了形であるか一歩進む |

`#print_language` で開始判断、構成、保存する仕様、対応する静的判断、規則を確認し、個別の定義は `#print` でたどってください。Lean の検査だけでは、規則が意図した言語と一致するか、既存の項の振る舞いが保存されるかは分かりません。

`#print_guarantees` は未証明の命題も表示します。例えば、`Increment` は上限 `0` に反する一歩 `0 → 1` を追加します。

```lean
import Languages
import ExtensibleTypeSystem.Commands
open Languages.Counter

#print_guarantees Overflow
example : ¬ ETS.Preservation Overflow := overflow
```

## 推論規則を式で書く

`open ETS` で記法を有効にします。`[p, q] ─── j` は前提が `p` と `q`、結論が `j` の規則です。`[] ─── j` は前提を持ちません。次の例では STLC の適用規則を二通りに書き、基盤の定義と照合します。

```lean
import Languages.STLC.System
open ETS Languages.STLC
variable {E : Languages.STLC.Syntax} {m : Nat}
local notation:40 Γ:41 " ⊢ " e:41 " ∶ " A:41 => Judgment.has Γ e A
local infixr:70 " ⇒ₜ " => arr
local infixl:75 " ·ₐ " => app

def appTy (Γ : Env E m) (f x : Tm E m) (A B : Ty E) : IC (Judgment E) :=
  [Γ ⊢ f ∶ A ⇒ₜ B, Γ ⊢ x ∶ A] ─── Γ ⊢ f ·ₐ x ∶ B

example (Γ : Env E m) (f x : Tm E m) (A B : Ty E) :
    appTy Γ f x A B =
      IC.inferFrom [Judgment.has Γ f (arr A B), Judgment.has Γ x A]
        (Judgment.has Γ (app f x) B) := rfl

example (Γ : Env E m) (f x : Tm E m) (A B : Ty E) :
    typing (.appTy m Γ f x A B) = appTy Γ f x A B := rfl
```

`⋃ᵢ x : A, r x` は `IC.collect (fun x : A => r x)`、`R ⊕ᵢ S` は `IC.sum R S` です。各前提は合成後の体系で導出します。前提の個数が引数に依存するときは、位置の型と各位置の判断を `IC.inferEach` に直接渡せます。

```lean
import ExtensibleTypeSystem
open ETS

def successor : IC Nat := ⋃ᵢ n : Nat, [n] ─── n + 1
def zero : IC Nat := [] ─── 0
def allBelow (n : Nat) : IC Nat := IC.inferEach ⟨Fin n, Fin.val⟩ n

example : Derives (successor ⊕ᵢ zero) 1 := by
  refine .apply (.inl ⟨0, ⟨rfl⟩⟩) ?_
  intro i
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact .apply (.inr ⟨rfl⟩) (fun p => nomatch p)
```

## 構文と束縛

`Binding.Signature` では、`Op` が構成子を、`children` が子の位置と各位置の束縛を指定します。子の列 `⟪⟫`、`⟪x⟫`、`⟪x, y⟫` はそれぞれ `Empty`、`Unit`、`Bool` 上の関数です。二項の場合は `true` が左、`false` が右です。任意個の子には `Fin n` などを使えます。

System F の `lam` は型を一つと、項変数を一つ束縛する本体を取ります。`tabs` は型変数を一つ束縛します。番号は外側の変数から順に付け、新しい変数を末尾に加えます。

```lean
import Languages.SystemF.System
open ETS Languages.SystemF
variable {E : Languages.SystemF.Syntax}

def identity : Tm E 0 0 := tabs (lam (tvar 0) (var 0))
example {n m : Nat} (A : Ty E n) (e : Tm E n (m+1)) :
    lam A e = ((ops ⊕ₛ E).node (.inl Op.lam) ⟪A, e⟫ : Tm E n m) := rfl

#check Binding.TwoLevel.subst_subst
#check Binding.Visibility.subst_subst
```

`Binding.TwoLevel` は型と項の二層を扱います。カテゴリーごとに参照できる変数種を指定する場合は `Binding.Visibility` を使います。どちらも任意の構文シグネチャに対して、名前変更と代入の恒等則二つと合成則四つを提供します。型付けを保つことは別の証明対象です。

## 別の API の型を使う拡張

次の STLC の例では、`atoms` が型定数を、`tokens` が項定数を追加します。`tokenRules` は両者の注入経路を引数に取るので、合成順を変える場合も同じ規則を利用できます。`⊕ₛ` は構文シグネチャの直和、`⊕ₗ` は意味論の成分の合成です。`assemble` は基盤の左側の成分 `host E` と、引数で渡した右側の成分を合成します。

```lean
import Languages.STLC.Safety
open ETS Languages.STLC

inductive Atom : Binding.TwoLevel.Cat → Type where | atom : Atom .ty
inductive Token : Binding.TwoLevel.Cat → Type where | token : Token .tm

def atoms : Languages.STLC.Syntax where
  Op := Atom
  children _ := ⟨Empty, ⟪⟫⟩
def tokens : Languages.STLC.Syntax where
  Op := Token
  children _ := ⟨Empty, ⟪⟫⟩

variable {E : Languages.STLC.Syntax}
def atom (p : atoms.Path E) : Ty E :=
  (Binding.Signature.Path.right (D := ops) p).node Atom.atom ⟪⟫
def token (q : tokens.Path E) {m : Nat} : Tm E m :=
  (Binding.Signature.Path.right (D := ops) q).node Token.token ⟪⟫

def tokenRules (p : atoms.Path E) (q : tokens.Path E) : Component E :=
  { Fragment.empty with
    rules := ⋃ᵢ m : Nat, ⋃ᵢ Γ : Env E m, [] ─── Judgment.has Γ (token q) (atom p)
    values := fun _ => IC.facts (fun x => x.2 = token q) }

abbrev ext := atoms ⊕ₛ tokens
abbrev parts : Parts := ⟨ext, tokenRules (.left .here) (.right .here)⟩
abbrev a : Ty ext := atom (.left .here)
abbrev t {m} : Tm ext m := token (.right .here)

theorem typed (Γ : Env ext m) : parts.Has Γ t a :=
  .apply (.inr ⟨m, Γ, ⟨rfl⟩⟩) (fun i => nomatch i)

def call : Tm ext 0 := app (lam a (var 0)) t
example : OK parts.lang () call a :=
  parts.appTy (parts.lamTy (parts.varTy (Binding.snoc Fin.elim0 a) 0)) (typed _)
example : parts.lang.dyn.Step () call t := .root (.inl (.beta a (var 0) t))
```

この例の二つの `example` が示すのは `call` の型付けと一歩です。STLC と System F の `assemble` では評価判断は一つです。拡張後の言語全体については、`Parts.compose` に次の証明を渡すと進行性と型保存が得られます。

1. `Compatible`：追加の型付け規則が名前変更と代入を保ち、基盤の項に対する導出を基盤の規則で反転できること。
2. `Cases (Ready …)`：追加規則の結論が閉じた項なら、一歩進むか、型の合う消去操作を考慮しても進行性を保つ値であること。
3. `Guarantees.Roots` と `Guarantees.Frames`：追加した根規則とフレームがそれぞれ型保存の条件を満たすこと。

両命題から `ETS.soundness_of` で健全性を導けます。これらの条件はこの証明方法の十分条件です。複数の API を加えた場合は、`IC.Cases.sum` で成分ごとに証明を分け、各成分の前提と帰納法の仮定には合成後の体系を使います。

## 評価判断と評価文脈

`Fragment` の `values` には合成後の静的導出が渡されます。`Frame` と `fill` はさらに終了形を、`root` はさらにフレーム全体とその作用を参照できます。各成分を `⊕ₗ` で合成してから、`Fragment.language` に開始判断と型付け判断を渡します。

評価判断を追加する場合は、`Fragment.embed` に判断の写像と、写像の前後で構成の型が一致する証明を渡します。根規則から `Segments` で指定できるのは、両端の判断、禁止するフレームの作用、穴を埋めた結果です。途中の判断には別の API が追加した判断も含まれます。禁止条件は同じ判断に戻る一段の作用を外延的な等しさで識別します。複数の評価判断にわたる証明には `Guarantees.compose` を使います。

## System F + fix + ST

`Languages.SystemF.WithFix` は System F に多相不動点を加えた言語です。`WithST` は同じ型付け規則に ST と STRef を加え、型消去後の項を名前呼びで評価します。次の例は `runST` の中で参照を作り、その内容を読み出すプログラムです。`tabs` が状態変数 `s` を束縛し、`lam` が参照を束縛します。

```lean
import Languages.SystemF.LocalState.Laws
import Languages.SystemF.Counterexample.Definability
import Languages.SystemF.Backtranslation.Adequacy
import ExtensibleTypeSystem.Commands
open Languages.SystemF Languages.SystemF.ST

#check_language Languages.SystemF.WithFix

def program : Closed WithST.source :=
  runST unitTy (tabs (
    let s := tvar (E := WithST.source) (n := 1) 0
    let ref := stref s unitTy
    bindM s ref unitTy (newSTRef s unitTy unitVal)
      (lam ref (readSTRef s unitTy (var 0)))))

#check WithST.Typed program unitTy
#check WithST.initial program
#check Erased.compile program
#print_language Languages.SystemF.WithST
#check_language Languages.SystemF.WithST
#check WithST.typeSafety
#check WithST.access_isolated
#check WithST.noninterference
#check WithST.replay
#check WithST.supply_independent
#check WithST.run_pure_equiv
#check WithST.run_write_read_equiv
#check WithST.NoStrict.contextualPreservation
#check WithST.NoStrict.oldDefinability
#check WithST.not_contextualPreservation
#check WithST.not_oldDefinability
#check WithST.erasureSafety
#check WithST.Allocation.cell 0 0 (unitTy : Ty WithST.ops 0)
#check WithST.Instrumented.Exec.newRef
#check WithST.Instrumented.Eval.specialize
#check WithST.Instrumented.Fault.action
#print Languages.SystemF.WithST.extensions
#print Languages.SystemF.WithST.PureSafety
#print Languages.SystemF.WithST.ExecutionSafety
#print Languages.SystemF.WithST.PureCompatibility
#print Languages.SystemF.WithST.ExecutionCompatibility
#print Languages.SystemF.WithST.ErasureSafety
```

`WithST.source` では実行時の領域や番地を直接記述できません。`WithST.Typed` は公開項そのものの型付けを表す命題です。`#check` は命題の成立を証明しません。`WithST.initial` からの最初の一歩で型を消去します。各 `runST` は空の局所ストアで実行を開始し、終了時にストアを破棄します。

`newSTRef` は初期値を評価せずに参照を作ります。`readSTRef r` と `writeSTRef r x` は、アクションを弱頭正規形まで評価するときに `r` を調べます。セルの読出しと書込みはアクションの実行時に起きます。`writeSTRef` は `x` を評価せずに格納し、`()` を返します。

`modifySTRef` は更新結果を評価せずに書き込みます。`modifySTRef'` は型消去後の更新結果を弱頭正規形まで評価します。例えば更新結果が `Λa. e` の場合、`WithFix` では型抽象自体が値ですが、`WithST` の正格な更新では `e` の型を消去した項が値になるまで書込みを待ちます。名前呼びの `WithST` では、格納した式を後で読むと再評価が起こり得ます。GHC のように評価結果を共有する場合と、評価回数やメモリ使用量は異なります。

`eqSTRef` と `neSTRef` は参照先の同一性を比較します。書込み結果の単位型と比較結果の真偽値型には、それぞれ `caseUnit` と `caseBool` で場合分けができます。`caseBool A e x y` は `e` が真なら `x`、偽なら `y` を選びます。

`#check_language` は `WithST` の進行性・型保存・健全性の証明と依存公理を検査します。`WithST.soundnessAt` は開始判断、通常評価、ST 実行の各判断で、有限実行後も元の型が保たれ、終了形か次の一歩に進めることを保証します。ST 実行の結果型だけは局所状態型を参照できます。

`WithST.typeSafety` と `WithST.access_isolated` は[定理1](docs/research/system-f-fix-st.md)の結論を与えます。型の付く閉じた公開項からの有限実行では、各ヒープのセルの型が保たれます。読出しと書込みの対象は、その操作を実行している領域の割当て済みセルに限られます。

定理2の `WithST.noninterference` と `WithST.replay` は、通常評価が値を返すまでの有限列を、中断中のヒープを取り替えても再現できることを示します。`WithST.supply_independent` により、閉じた公開項の収束は最初に使う領域番号に依存しません。

`WithST.Contextual` は、単位型を返すどの型付き公開文脈でも収束の有無が一致することを表します。定理2の二つの等式は、初期値 `u` や書込み値 `v` が発散する場合にも成立します。

- `run_pure_equiv`：`Public.runPure A u` は `runST` 内で `pure u` を実行し、`u` と文脈同値です。
- `run_write_read_equiv`：`Public.runWriteRead A u v` は `u` で参照を作り、`v` を書き込んで読み出します。この項は `v` と文脈同値です。

`WithST.NoStrict` は、公開項に正格更新 `modifySTRef'` が出現しないという条件です。未適用の定数や束縛子の下の出現も対象です。この条件は非正格更新 `modifySTRef` と参照比較 `eqSTRef` を許します。

- `WithST.NoStrict.contextualPreservation`（定理3）：`WithFix` で文脈同値な二つの閉項は、`NoStrict` を満たすどの型付き公開文脈でも区別できません。
- `WithST.NoStrict.oldDefinability`（系4）：`WithFix` の型を持つ `WithST` の閉項が `NoStrict` を満たすなら、同じ型の `WithFix` の閉項が存在し、`NoStrict` を満たす全ての型付き公開文脈で両者の収束の有無が一致します。

正格更新 `modifySTRef'` を許す `WithST` 全体では、定理3と系4の結論は成立しません。

- `not_contextualPreservation`（定理3の反証）：`WithFix` では、発散する関数項と、適用すると必ず発散するラムダ式を区別できません。`WithST` の公開文脈 `Strict.probe` は関数自体を評価するため、両者を区別します。
- `not_oldDefinability`（系4の反証）：`Strict.strictSecond` は旧型 `∀α. α → α → α` を持ち、第1引数を評価してから第2引数を返します。`WithFix` には、この項と `WithST` の全公開文脈で同じ振る舞いを示す項が存在しません。

[Moggi・Sabry（2001）](https://doi.org/10.1017/S0956796801004154) §6.4 に対応する安全性と型消去前後の評価の関係は、ETS の三命題とは別に検査できます。

- `PureSafety` は、型の付く入力の計装評価でエラーが起こらず、どの通常評価も既存領域に番地を追加せずに結果の型を保つことを要求します。
- `ExecutionSafety` は、項とストアに型が付くとき、計装評価でエラーが起こらず、どの ST 実行も既存セルの型を保つことを要求します。既存領域のうち、番地を追加できるのは実行中の領域だけです。実行後のストアとその領域の宣言は、番地の集合が一致しなければなりません。
- `PureCompatibility` と `ExecutionCompatibility` は、計装評価が成功すると、型消去後も同じ順序で領域と番地を確保し、対応する結果を返すことを要求します。逆方向では、型消去後の各有限評価に、同じ結果を返す計装評価か計装評価のエラーが対応します。
- `ErasureSafety` は、型の付く公開項の消去後に、終了形でも次の一歩に進める構成でもない状態に到達しないことを要求します。

`WithST.extensions` は既存の宣言を保ち、計装評価で記録した内容型で新しい位置を宣言します。領域名は全体で、番地は同じ領域内で一意です。型消去後の読出しと書込みは図6に従い、現在のストアの番地だけを調べます。参照比較では領域名と番地の両方を使います。

例えば `runST (newSTRef () >>= λ_. pure ())` の結果には参照が現れません。それでも、終了済みの領域の番地 0 に宣言できる内容型は `()` だけです。多相な計算に型引数を渡すと、結果と割当て記録の両方に同じ型が代入されます。`modifySTRef'` が多相な更新結果を強制しただけの場合、未適用の型変数は局所宣言に残ります。

`WithFix` と `WithST` はどちらも ETS の進行性・型保存・健全性の検査を通過します。`WithST.erasureSafety` は `ErasureSafety` の証明です。計装評価に関する残りの四命題は未証明です。型安全性は停止性や GHC の最適化を含めた動作の一致を保証しません。

## 固定パラメータと保証の前提

固定環境を持つ言語は `L : G → ETS.Language` として定義します。環境と API の宣言をどう組み合わせるかは基盤言語が定めます。

例えば、回答型と操作の型を別々の API が宣言する場合、キーを直和で区別できます。次の表では `answer 3` と `opSig 3` を別々に検索できます。引数の個数 `n` は宣言の内容に含めるため、同じ操作に引数の個数だけが異なる二つの宣言を登録することはできません。`Ty E 0` は型変数を含まない型です。

```lean
import Languages.SystemF.System
open Languages.SystemF

abbrev Key := Nat ⊕ Nat
def answer (t : Nat) : Key := .inl t
def opSig (t : Nat) : Key := .inr t

variable (E : Languages.SystemF.Syntax)
def Payload : Key → Type
  | .inl _ => Ty E 0
  | .inr _ => Σ n, (Fin n → Ty E 0) × Ty E 0

abbrev Table := (k : Key) → Option (Payload E k)
example (g : Table E) : Option (Ty E 0) := g (answer 3)
example (g : Table E) : Option (Σ n, (Fin n → Ty E 0) × Ty E 0) := g (opSig 3)
```

次の例ではカウンターの遷移表を固定し、遷移が値を増やさないことを前提にします。`#check_language L` は `L.PreservationReq` を三定理に、`L.ProgressReq` を進行性と健全性に追加して照合します。

```lean
import Languages.Counter.System
import ExtensibleTypeSystem.Commands
open ETS Languages.Counter

def single (m : Extension) := counter [m]
def single.PreservationReq := Valid
def single.ProgressReq (_ : Extension) := True

theorem single.progress : Guarantees.progressGoal single PreservationReq ProgressReq :=
  fun m h _ => (certify [⟨m, h⟩]).1
theorem single.preservation : Guarantees.preservationGoal single PreservationReq :=
  fun m h => (certify [⟨m, h⟩]).2
theorem single.soundness : Guarantees.soundnessGoal single PreservationReq ProgressReq :=
  Guarantees.soundnessOf single PreservationReq ProgressReq progress preservation

#check_language single
```

前提付きの定理を使うには、対象の環境で前提が成立することも示す必要があります。前提を満たす環境の存在は、これらの三定理だけからは従いません。

## System FC の保証と拡張

拡張のない `Languages.SystemFC.Base` では、`Base.preservation` が全評価判断での型保存を保証します。前提は大域環境の整形式性 `WellFormed` です。`Base.progress` と `Base.soundness` は、さらに公理の制約 `GoodAxioms` を要求します。

`Base.soundness` によれば、空の局所文脈で型の付く項から有限回の簡約で到達した項は、元の型を持ち、値か、値にキャストを施した項か、さらに一歩進める項です。`Base.progressTypes` は、型変数だけを任意個含む局所文脈でも進行性を保証します。[原論文の規則と本研究での解釈](docs/research/system-fc.md)も参照してください。

次の例では、`#check_language` が三定理を検査します。`example` は大域環境が空の場合に二つの前提を証明し、健全性を導きます。

```lean
import Languages.SystemFC.Safety
import ExtensibleTypeSystem.Commands
open Languages.SystemFC

#check_language Languages.SystemFC.Base
#print Base.progressInTypeContexts
#check Base.progressTypes
#check Base.consistent

example : ETS.Soundness (Base .empty) := by
  apply Base.soundness
  · simp [Base.PreservationReq, WellFormed, Parameter.empty]
  · simp [Base.ProgressReq, GoodAxioms, Parameter.empty]
```

`Languages.SystemFC` では、`Base` に ST と STRef を加えた構成が `WithST` です。一般再帰は `Base` の再帰的なデータ型と `case` で表せます。`WithST.source` で書いたプログラムには、`WithST.Typed` で型付けの命題を、`WithST.initial` で評価の開始構成を指定します。System FC は型引数とキャストを残して評価します。

`WithST.initial` は空の動的宣言と実行対象の項の組を返します。`runST` が終了すると、その領域のセル型は宣言に残りますが、セルの内容は読み書きできません。

`ST.readSTRef r` と `ST.writeSTRef r x` は、GHC 9.8.4 の `GHC.STRef` のソース定義に従い、アクションが弱頭正規形になるまでに `r` を評価します。配布版のように照合を実行時まで遅らせるには、`pure r >>= readSTRef`、`pure r >>= λp. writeSTRef p x` と書きます。`modifySTRef'` でアクション自体を強制すると、この違いを観測できます。

`WithST` と `Full` には、FC のデータ型 `Unit` と `Bool` を宣言した大域環境を渡します。`.standard` はこの二つだけを宣言した環境です。独自の宣言を加える場合は、`Parameter.standard` の型名と構成子を保った環境を `WithPrelude` に渡します。`caseUnit` と `caseBool` は FC の `case` で分岐します。

`ST.newSTRef A s x` の型引数は GHC の `newSTRef @a @s` と同じく、内容型、状態型の順です。`ST.readSTRef s A r` と `ST.writeSTRef s A r x` は状態型、内容型の順です。

`Full` は `WithST` に Prompt と Control を加えます。次の例ではタグ `3` だけに回答型として単位型を登録します。

```lean
import Languages.SystemFC.LocalState.Equivalence
import ExtensibleTypeSystem.Commands
open Languages.SystemFC

def localRead : Tm WithST.source 0 0 0 :=
  ST.runST unitTy (tabs .star (
    let s := tvar (E := WithST.source) (n := 1) 0
    let ref := ST.stref s unitTy
    ST.bindM s ref unitTy (ST.newSTRef unitTy s unitVal)
      (lam ref (ST.readSTRef s unitTy (var 0)))))

#check WithST.Typed .standard localRead unitTy
#check WithST.initial localRead
#print_guarantees WithST
#check WithST.theorem1
#check WithST.Erased.noninterference
#check WithST.typed_replay
#check WithST.supply_independent
#check WithST.run_pure_equiv
#check WithST.run_write_read_equiv

def input : Full.Input :=
  (.standard, fun key => if key.index = 3 then some unitTy else none)
def program : Tm Full.source 0 0 0 := Prompt.delim .regular 3 unitTy unitVal

#check Full.Typed input program unitTy
#check Full.initial program
#print_guarantees Full
#print Full.PreservationReq
#print Full.ProgressReq
```

`#check WithST.Typed .standard localRead unitTy` は、型付けを表す式が命題であることを確認します。`WithST.soundness` は `PreservationReq` と `ProgressReq` を満たす任意の大域環境を対象とします。`#print_guarantees WithST` が「証明なし」と表示するのは全モードの型保存です。健全性の証明には開始モードの型保存 `WithST.preservationAtStart` を使います。

定理1の `WithST.theorem1` は、型付き開始構成からの任意の有限実行で、結果型と各ヒープの整形式性が保たれ、終了形に達するか次の一歩に進めることを保証します。読書きの対象は現在の領域に割当て済みのセルに限られ、比較する二つの参照の領域は一致します。終了した領域の番号が再び実行に使われることはありません。

定理2の `WithST.Erased.noninterference` と `WithST.Erased.replay` は、消去後の通常評価が値に達するまで、中断中のヒープを替えても同じ長さと記録の区間を再現できることを示します。両方の開始構成に型が付けば、`WithST.typed_replay` により、対応する型付き実行が得られます。消去で省かれる歩があるため、復元した二つの実行の歩数は一致するとは限りません。`WithST.replay_under` は、型付き評価で指定した穴の内側を進む区間について歩数と記録を保ちます。

`WithST.supply_independent` により、型付き公開閉項の収束は初めに予約した領域番号の個数に依存しません。`WithST.run_pure_equiv` と `WithST.run_write_read_equiv` は、同じ型の公開閉項 `u`、`v` について、次の二式を証明します。`≈` は、単位型を返す任意の型付き公開文脈で収束の有無が一致することを表します。文脈は `modifySTRef'` を含んでもよく、`u`、`v` の収束は前提に含みません。

```text
runST (pure u) ≈ u
runST (do r ← newSTRef u; writeSTRef r v; readSTRef r) ≈ v
```

`Full` については、`#print_guarantees` が進行性・型保存・健全性を「証明なし」と表示します。局所ストアをまたぐ継続の捕捉や型抽象を越える捕捉の扱いは研究対象です。

## 研究資料

- [ETS の全体設計](docs/research/ets-design.md)
- [System F、一般再帰と局所状態](docs/research/system-f-fix-st.md)
- [System FC](docs/research/system-fc.md)
