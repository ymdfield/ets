# ets のモジュール案内

## 汎用ライブラリ

入口は [ExtensibleTypeSystem](ExtensibleTypeSystem.lean) です。[Core](ExtensibleTypeSystem/Core.lean) だけでも読み込めます。

- [IndexedContainer](ExtensibleTypeSystem/Core/IndexedContainer.lean)：`IC`、`Tree`、`Derives`
- [ReductionSemantics](ExtensibleTypeSystem/Core/ReductionSemantics.lean)：評価文脈、動的意味論、一歩と有限実行、`step_iff`
- [Language](ExtensibleTypeSystem/Core/Language.lean)：静的判断と構成の接続
- [Safety](ExtensibleTypeSystem/Core/Safety.lean)：進行性・型保存・健全性の命題と一般定理
- [Container](ExtensibleTypeSystem/Libraries/Container.lean)：空の規則、前提のない規則、位置に依存する前提、直和と注入経路
- [Binding](ExtensibleTypeSystem/Libraries/Binding.lean)：環境の末尾への追加 `snoc`、スコープ付き構文、名前変更、弱化、同時代入、恒等則と合成則
- [Scoped](ExtensibleTypeSystem/Libraries/Scoped.lean)：カテゴリーごとのスコープ、構文シグネチャと注入経路、環境操作の恒等則・合成則と構文拡張
- [Visibility](ExtensibleTypeSystem/Libraries/Visibility.lean)：参照できる変数種の関係から構成するスコープ、名前変更と同時代入の六法則
- [TwoLevel](ExtensibleTypeSystem/Libraries/TwoLevel.lean)：型と項の二層の構文に対する名前変更と同時代入の六法則、構文拡張との可換性
- [Mode](ExtensibleTypeSystem/Libraries/Mode.lean)：意味論の成分 `Fragment`、評価判断の埋め込み、評価文脈の区間 `Segments`、収束と循環、根簡約の観測 `Dynamics.traces` と有限列 `Dynamics.Segment`
- [Composition](ExtensibleTypeSystem/Libraries/Composition.lean)：混合導出の帰納法と反転、消去操作に対する進行性、根規則とフレームの保存性の合成、言語族に対する命題
- [Diamond](ExtensibleTypeSystem/Libraries/Diamond.lean)：局所菱形性から推移閉包の合流性を導く定理
- [Noninterference](ExtensibleTypeSystem/Libraries/Noninterference.lean)：System F・System FC に共通する記録付き評価区間の非干渉
- [Simulation](ExtensibleTypeSystem/Libraries/Simulation.lean)：番号の対応を保つ一歩の模倣と収束の保存・反映
- [Fresh](ExtensibleTypeSystem/Libraries/Fresh.lean)：生成順に発行する番号の部分全単射
- [Projection](ExtensibleTypeSystem/Libraries/Projection.lean)：決定的な評価への射影、有限列の復元、収束対応

## 個別に読み込むモジュール

- [Commands](ExtensibleTypeSystem/Commands.lean)：定義の表示、命題と公理依存の照合

## 利用者側の定義と証明

入口は [Languages](Languages.lean) です。

- [STLC/System](Languages/STLC/System.lean)：単純型付きラムダ計算の構文、型付け、名前呼び評価、拡張のない言語 `Languages.STLC.Base`
- [STLC/Substitution](Languages/STLC/Substitution.lean)：型付け導出の帰納法、名前変更と項代入の補題
- [STLC/Safety](Languages/STLC/Safety.lean)：STLC の拡張に対する証明条件、基盤規則の証明、`Languages.STLC.Base` の健全性
- [Counter/System](Languages/Counter/System.lean)：上限付きカウンターと証明の合成定理
- [Counter/Examples](Languages/Counter/Examples.lean)：API の宣言、文脈下の一歩、型保存の反例

### System F

- [System](Languages/SystemF/System.lean)：構文、型付け、名前呼び評価、`Base`
- [Substitution](Languages/SystemF/Substitution.lean)：型付け導出の帰納法、改名、型と項の同時代入
- [Erasure](Languages/SystemF/Erasure.lean)：型消去先の構文、代入と評価
- [API/Fix](Languages/SystemF/API/Fix.lean)、[Composition](Languages/SystemF/Composition.lean)：多相不動点、`WithFix` と `WithST` の合成
- [API/ST/Syntax](Languages/SystemF/API/ST/Syntax.lean)、[Store](Languages/SystemF/API/ST/Store.lean)：ST・STRef の公開操作、実行時構文、ストアと参照の型付け
- [API/ST/Erasure](Languages/SystemF/API/ST/Erasure.lean)、[Dynamics](Languages/SystemF/API/ST/Dynamics.lean)、[Instrumented](Languages/SystemF/API/ST/Instrumented.lean)：型消去、通常評価と ST 実行、計装評価

#### 型安全性と隔離（定理1）

- [Safety/Base](Languages/SystemF/Safety/Base.lean)、[Fix](Languages/SystemF/Safety/Fix.lean)：基盤規則と多相不動点の進行性・型保存・健全性
- [Issued](Languages/SystemF/Safety/Issued.lean)、[Demand](Languages/SystemF/Safety/Demand.lean)：領域番号の上界、一歩の一意性、評価要求木
- [Store](Languages/SystemF/Safety/Store.lean)、[Value](Languages/SystemF/Safety/Value.lean)：ストア操作、型消去と計装評価の保証命題、値の具体化
- [Progress](Languages/SystemF/Safety/Progress.lean)：`WithST` の型安全性と有限実行での読書きの隔離
- [Restore](Languages/SystemF/Safety/Restore.lean)、[Stuck](Languages/SystemF/Safety/Stuck.lean)：終了形と行き詰まりからの計装導出の復元

#### 観測と局所計算（定理2）

- [Observation/Context](Languages/SystemF/Observation/Context.lean)：両言語の文脈同値性、観測文脈への代入、定理3・系4の命題
- [Observation/Fix](Languages/SystemF/Observation/Fix.lean)、[Unit](Languages/SystemF/Observation/Unit.lean)：`WithFix` の評価の決定性、閉じた代入と β 簡約、単位型での観測と型消去後の収束
- [LocalState/Operations](Languages/SystemF/LocalState/Operations.lean)、[Noninterference](Languages/SystemF/LocalState/Noninterference.lean)：公開操作の型付け、局所計算の評価列、非干渉
- [RegionRelation](Languages/SystemF/LocalState/RegionRelation.lean)、[RegionStep](Languages/SystemF/LocalState/RegionStep.lean)：領域番号の対応、代入と評価の一歩の保存
- [Equivalence](Languages/SystemF/LocalState/Equivalence.lean)、[Laws](Languages/SystemF/LocalState/Laws.lean)：初期領域番号からの独立性と二つの文脈同値性

#### 正格更新の有無と定理3・系4

- [Counterexample/Head](Languages/SystemF/Counterexample/Head.lean)、[Strict](Languages/SystemF/Counterexample/Strict.lean)：旧言語で文脈同値な項と、正格更新で両者を区別する定理3の反例
- [OldDemand](Languages/SystemF/Counterexample/OldDemand.lean)、[Definability](Languages/SystemF/Counterexample/Definability.lean)：旧項が要求する引数の制約と系4の反例
- [Observation/NoStrict](Languages/SystemF/Observation/NoStrict.lean)、[Preservation](Languages/SystemF/Observation/Preservation.lean)：正格更新を含まない項と観測文脈、定理3の系4への帰着
- [Backtranslation/Adequacy](Languages/SystemF/Backtranslation/Adequacy.lean)：逆翻訳前後の収束の一致、正格更新を除いた系4と定理3の証明

#### 逆翻訳と評価の対応

`Backtranslation` 直下に逆翻訳と共通補題を置き、評価の対応を示す証明は対象別に分けています。

- [Types](Languages/SystemF/Backtranslation/Types.lean)、[Terms](Languages/SystemF/Backtranslation/Terms.lean)：型と項の逆翻訳、単位型での収束の一致から系4への導出
- [Operations](Languages/SystemF/Backtranslation/Operations.lean)、[Handler](Languages/SystemF/Backtranslation/Handler.lean)：公開操作と `runST` の逆翻訳と型付け
- [Prefix](Languages/SystemF/Backtranslation/Prefix.lean)、[Numbers](Languages/SystemF/Backtranslation/Numbers.lean)、[Primitives](Languages/SystemF/Backtranslation/Primitives.lean)：有限接頭列、Church 数と参照比較、操作の頭部簡約
- 履歴の再実行：[Replay/Origin](Languages/SystemF/Backtranslation/Replay/Origin.lean)、[Search](Languages/SystemF/Backtranslation/Replay/Search.lean)、[Execution](Languages/SystemF/Backtranslation/Replay/Execution.lean)、[Trace](Languages/SystemF/Backtranslation/Replay/Trace.lean)
- 参照の出現と局所ヒープの対応：[Heap/Layout](Languages/SystemF/Backtranslation/Heap/Layout.lean)、[Cells](Languages/SystemF/Backtranslation/Heap/Cells.lean)、[Birth](Languages/SystemF/Backtranslation/Heap/Birth.lean)、[History](Languages/SystemF/Backtranslation/Heap/History.lean)、[Actions](Languages/SystemF/Backtranslation/Heap/Actions.lean)
- 通常評価：[Eval/Demand](Languages/SystemF/Backtranslation/Eval/Demand.lean)、[Outcome](Languages/SystemF/Backtranslation/Eval/Outcome.lean)、[Inspect](Languages/SystemF/Backtranslation/Eval/Inspect.lean)、[Ordinary](Languages/SystemF/Backtranslation/Eval/Ordinary.lean)
- ST 実行と入れ子の `runST`：[Exec/Stack](Languages/SystemF/Backtranslation/Exec/Stack.lean)、[Event](Languages/SystemF/Backtranslation/Exec/Event.lean)、[Phase](Languages/SystemF/Backtranslation/Exec/Phase.lean)、[Run](Languages/SystemF/Backtranslation/Exec/Run.lean)

### System FC

- [System](Languages/SystemFC/System.lean)：`Base`、大域環境ごとの三命題、型変数を含む文脈での進行性
- [Syntax](Languages/SystemFC/Syntax.lean)：構文、七カテゴリーのスコープ、名前変更、同時代入
- [Environment](Languages/SystemFC/Environment.lean)：局所文脈、構成子宣言、大域環境、追加宣言の表、分岐の文脈
- [Prelude](Languages/SystemFC/Prelude.lean)：`Unit` と `Bool` のデータ型宣言、構成子、分岐、標準宣言を含む大域環境
- [Static](Languages/SystemFC/Static.lean)：判断、静的規則の引数と副条件、前提と結論
- [Axioms](Languages/SystemFC/Axioms.lean)：大域環境の整形式性と公理の制約
- [Lifting](Languages/SystemFC/Lifting.lean)：coercion の lifting、`S_KPush` の前提
- [Dynamics](Languages/SystemFC/Dynamics.lean)：評価判断、終了形、フレーム、根規則
- [Consistency](Languages/SystemFC/Consistency.lean)：値型、整合性、型の並列書換えと合流先
- [Erasure](Languages/SystemFC/Erasure.lean)：型消去と消去後の言語

#### `Base` の健全性

- [Safety](Languages/SystemFC/Safety.lean)：定理34 `preservation`、定理51 `progressTypes`、開始判断での `progress` と `soundness`
- [Canonical](Languages/SystemFC/Safety/Canonical.lean)、[Progress](Languages/SystemFC/Safety/Progress.lean)：補題49・50の標準形と値型、型変数だけを含む文脈での進行性

##### `Typing`：型形成と型付け

- [Inversion](Languages/SystemFC/Safety/Typing/Inversion.lean)：項の型付けの反転
- [Formation](Languages/SystemFC/Safety/Typing/Formation.lean)：項と等式証拠の導入規則
- [Types](Languages/SystemFC/Safety/Typing/Types.lean)：型の帰納法、同時代入、型適用列の単射性
- [Kinding](Languages/SystemFC/Safety/Typing/Kinding.lean)：文脈の整形式性、kind の一意性、弱化と代入
- [Regularity](Languages/SystemFC/Safety/Typing/Regularity.lean)：証拠と項の型の整形式性

##### `Rewriting`：型の書換えと整合性

- [Rewrite](Languages/SystemFC/Safety/Rewriting/Rewrite.lean)、[Patterns](Languages/SystemFC/Safety/Rewriting/Patterns.lean)：型書換え、値型の先頭の保存、左線形パターン
- [Diamond](Languages/SystemFC/Safety/Rewriting/Diamond.lean)：補題43・44の局所菱形性と合流性
- [Completeness](Languages/SystemFC/Safety/Rewriting/Completeness.lean)：補題47・48の型書換えの完全性と `Base.consistent`

##### `Preservation`：型の一意性とキャストの型保存

- [Uniqueness](Languages/SystemFC/Safety/Preservation/Uniqueness.lean)：証拠と項の型の一意性
- [Casts](Languages/SystemFC/Safety/Preservation/Casts.lean)：フレームとキャストの簡約規則の型保存、根簡約から全評価判断への合成

##### `Substitution`：束縛と代入

- [Binding](Languages/SystemFC/Safety/Substitution/Binding.lean)、[Evidence](Languages/SystemFC/Safety/Substitution/Evidence.lean)：束縛下の同時代入と証拠の型付け
- [Telescope](Languages/SystemFC/Safety/Substitution/Telescope.lean)、[Terms](Languages/SystemFC/Safety/Substitution/Terms.lean)：枝の文脈、項の同時代入、三種類の β 簡約の型保存

##### `Constructors`：構成子とキャスト

- [Constructor](Languages/SystemFC/Safety/Constructors/Constructor.lean)、[Iota](Languages/SystemFC/Safety/Constructors/Iota.lean)：構成子の部分適用と飽和適用、`S_Iota` の型保存
- [LiftUnique](Languages/SystemFC/Safety/Constructors/LiftUnique.lean)、[Lift](Languages/SystemFC/Safety/Constructors/Lift.lean)：lifting の一意性、存在性、型付け
- [KPush](Languages/SystemFC/Safety/Constructors/KPush.lean)：`S_KPush` の簡約先の存在と型保存

#### System FC の拡張

- [Composition](Languages/SystemFC/Composition.lean)：`WithST` と `Full` の公開構文、大域宣言と開始構成、保証の前提と命題
- [ST/Syntax](Languages/SystemFC/API/ST/Syntax.lean)：公開操作の型と role、領域と位置の寿命
- [ST/Store](Languages/SystemFC/API/ST/Store.lean)、[ST/Dynamics](Languages/SystemFC/API/ST/Dynamics.lean)：動的宣言とストアの型付け、評価スタック、領域の発行と実行規則
- [Prompt](Languages/SystemFC/API/Prompt.lean)、[Control](Languages/SystemFC/API/Control.lean)：回答型の宣言と参照、区切り、継続の捕捉

#### System FC + ST の証明

- [Safety](Languages/SystemFC/LocalState/Safety.lean)：定理1、開始判断の健全性と領域隔離
- [Equivalence](Languages/SystemFC/LocalState/Equivalence.lean)：定理2、型付き公開文脈での二つの局所計算の等式

##### `Typing`：合成後の静的判断

- [Static](Languages/SystemFC/LocalState/Typing/Static.lean)：合成後の静的判断、終了判断と構成の型付け
- [Kinding](Languages/SystemFC/LocalState/Typing/Kinding.lean)：ストア宣言の一意性と領域名を保つ型代入
- [Inversion](Languages/SystemFC/LocalState/Typing/Inversion.lean)：ST の型付けの反転と各セルの型付け
- [Primitives](Languages/SystemFC/LocalState/Typing/Primitives.lean)：公開操作の型スキームの具体化と反転
- [Formation](Languages/SystemFC/LocalState/Typing/Formation.lean)：ストアを加えた文脈での型形成と状態引数の等式
- [Regularity](Languages/SystemFC/LocalState/Typing/Regularity.lean)：公開操作の型の形成と等式・項の正則性
- [Uniqueness](Languages/SystemFC/LocalState/Typing/Uniqueness.lean)：ST の射影と実行判断を含む等式証拠と項の型の一意性
- [Consistency](Languages/SystemFC/LocalState/Typing/Consistency.lean)：ST の等式証拠と領域名の一致

##### `Regions`：評価位置と領域の隔離

- [World](Languages/SystemFC/LocalState/Regions/World.lean)：型付き簡約列での領域番号の単調性と再発行の禁止
- [Access](Languages/SystemFC/LocalState/Regions/Access.lean)：読書きの構文と型付き評価区間の再現
- [Focus](Languages/SystemFC/LocalState/Regions/Focus.lean)：評価位置の領域と動的宣言の対応
- [Path](Languages/SystemFC/LocalState/Regions/Path.lean)：任意の評価経路における型付けと現領域への表現等式
- [Isolation](Languages/SystemFC/LocalState/Regions/Isolation.lean)：読書きの対象領域と番地、比較する二つの位置の領域の一致

##### `Store`：ストアを保つ代入とヒープ操作

- [Evidence](Languages/SystemFC/LocalState/Store/Evidence.lean)：等式証拠の同時代入と空ストアへの移送
- [Stores](Languages/SystemFC/LocalState/Store/Stores.lean)：束縛子の下でのストア宣言の対応、領域とセルの追加
- [Plain](Languages/SystemFC/LocalState/Store/Plain.lean)：動的宣言と位置の型注記の一致を保つ弱化
- [Substitution](Languages/SystemFC/LocalState/Store/Substitution.lean)：ストア宣言の対応を伴う項の同時代入
- [Beta](Languages/SystemFC/LocalState/Store/Beta.lean)：三つの β 簡約と構成子の分岐簡約での型保存
- [Operations](Languages/SystemFC/LocalState/Store/Operations.lean)：公開操作の導入と書込み・更新の展開後の型付け
- [Heap](Languages/SystemFC/LocalState/Store/Heap.lean)：領域開始とヒープ操作の型保存

##### `Lifetime`：領域の終了と宣言の可視範囲

- [Retire](Languages/SystemFC/LocalState/Lifetime/Retire.lean)：領域終了の置換と型代入の可換性
- [RetireEnv](Languages/SystemFC/LocalState/Lifetime/RetireEnv.lean)：領域宣言の削除と外側の型の不変性
- [RetireEvidence](Languages/SystemFC/LocalState/Lifetime/RetireEvidence.lean)：領域終了後の型形成と等式証拠の移送
- [Exit](Languages/SystemFC/LocalState/Lifetime/Exit.lean)：領域終了時の返却項の型保存
- [Scope](Languages/SystemFC/LocalState/Lifetime/Scope.lean)：動的宣言を検査する文脈と可視な型変数
- [Finish](Languages/SystemFC/LocalState/Lifetime/Finish.lean)：領域終了後の動的宣言と位置の照合
- [Return](Languages/SystemFC/LocalState/Lifetime/Return.lean)：束縛子の下にある返却位置の型注記
- [Outer](Languages/SystemFC/LocalState/Lifetime/Outer.lean)：終了する領域の外側にある項と証拠の不変性
- [Visibility](Languages/SystemFC/LocalState/Lifetime/Visibility.lean)：領域開始と `seq` 終了時の宣言の可視範囲

##### `Stack`：評価スタックと束縛子

- [PlainSubst](Languages/SystemFC/LocalState/Stack/PlainSubst.lean)：動的宣言に照らした同時代入の条件
- [Specialize](Languages/SystemFC/LocalState/Stack/Specialize.lean)：型適用に伴う位置の照合と弱化の可換性
- [SpecializeScope](Languages/SystemFC/LocalState/Stack/SpecializeScope.lean)：型抽象列の途中での代入と宣言の整形式性
- [EvalStack](Languages/SystemFC/LocalState/Stack/EvalStack.lean)：通常評価のスタックの反転
- [MatchStack](Languages/SystemFC/LocalState/Stack/MatchStack.lean)：参照引数の照合位置と関数適用
- [ExecStack](Languages/SystemFC/LocalState/Stack/ExecStack.lean)：通常評価と実行フレームの重なり
- [ValueStack](Languages/SystemFC/LocalState/Stack/ValueStack.lean)：値の型抽象列と型適用・封印後のスタック
- [Endpoints](Languages/SystemFC/LocalState/Stack/Endpoints.lean)：等式の両端に現れる領域名の発行

##### `Preservation`：根簡約とフレームの型保存

- [ExecRoot](Languages/SystemFC/LocalState/Preservation/ExecRoot.lean)：実行判断の根と割当てにおけるスタックの保存
- [Change](Languages/SystemFC/LocalState/Preservation/Change.lean)：世界の変更と外側の型付きフレーム
- [EvalRoot](Languages/SystemFC/LocalState/Preservation/EvalRoot.lean)：通常評価に属する ST の根規則の保存性
- [LiftPlain](Languages/SystemFC/LocalState/Preservation/LiftPlain.lean)：構成子のキャスト移動と証拠に含まれる領域名
- [FCRoot](Languages/SystemFC/LocalState/Preservation/FCRoot.lean)：合成後の FC の根簡約の保存性
- [Overlap](Languages/SystemFC/LocalState/Preservation/Overlap.lean)：参照照合・実行判断と通常評価の経路の競合
- [Ordinary](Languages/SystemFC/LocalState/Preservation/Ordinary.lean)：キャストの内側の実行経路と全根規則の保存性
- [Frames](Languages/SystemFC/LocalState/Preservation/Frames.lean)：FC の評価フレーム、領域と継続の復元
- [AtStart](Languages/SystemFC/LocalState/Preservation/AtStart.lean)：開始判断の一歩の型保存

##### `Progress`：標準形と進行性

- [Canonical](Languages/SystemFC/LocalState/Progress/Canonical.lean)：構成子列・公開操作・位置を含む値の標準形
- [ValueHead](Languages/SystemFC/LocalState/Progress/ValueHead.lean)：キャスト前の値の型の復元
- [Measure](Languages/SystemFC/LocalState/Progress/Measure.lean)：通常評価と実行の進行性の帰納尺度
- [Application](Languages/SystemFC/LocalState/Progress/Application.lean)：関数と公開操作への項適用の進行性
- [Eval](Languages/SystemFC/LocalState/Progress/Eval.lean)：通常評価の進行性の帰納段階
- [Exec](Languages/SystemFC/LocalState/Progress/Exec.lean)：実行判断と開始判断の進行性

##### `Erased`：消去後の評価と非干渉

- [Erasure](Languages/SystemFC/LocalState/Erased/Erasure.lean)：ST を含む項の消去と項代入
- [Dynamics](Languages/SystemFC/LocalState/Erased/Dynamics.lean)：消去後の通常評価とアクション実行
- [Binding](Languages/SystemFC/LocalState/Erased/Binding.lean)：同時代入、構成子列、領域終了と消去の可換性
- [Noninterference](Languages/SystemFC/LocalState/Erased/Noninterference.lean)：中断中のヒープと評価区間の再現

##### `Simulation`：領域の対応と局所計算

- [RegionRelation](Languages/SystemFC/LocalState/Simulation/RegionRelation.lean)：局所計算と領域の対応、並行代入
- [RegionStep](Languages/SystemFC/LocalState/Simulation/RegionStep.lean)：消去後の一歩の模倣
- [Reflection](Languages/SystemFC/LocalState/Simulation/Reflection.lean)：簡約不能な項での値と一歩の反映
- [Laws](Languages/SystemFC/LocalState/Simulation/Laws.lean)：消去後の初期番号への非依存性と局所計算の文脈等式

##### `Projection`：型付き評価の射影

- [Cost](Languages/SystemFC/LocalState/Projection/Cost.lean)：管理歩の停止尺度とキャストの移動
- [Roots](Languages/SystemFC/LocalState/Projection/Roots.lean)：型付きの終了形と根簡約の消去像
- [Step](Languages/SystemFC/LocalState/Projection/Step.lean)：型付き開始構成からの一歩の射影

##### `Observation`：公開文脈と評価区間の復元

- [Public](Languages/SystemFC/LocalState/Observation/Public.lean)：公開構文で書いた二つの局所計算と閉項代入後の消去
- [PublicTyping](Languages/SystemFC/LocalState/Observation/PublicTyping.lean)：初期世界と公開項・観測文脈の型付け
- [Convergence](Languages/SystemFC/LocalState/Observation/Convergence.lean)：有限接頭列の復元、収束対応、予約番号への非依存性
- [Replay](Languages/SystemFC/LocalState/Observation/Replay.lean)：定理2、ヒープの交換と型付き区間の復元

## 検査

- [Checks](Checks.lean)：`lake test` の入口と保証の検査
- [Checks/Binding](Checks/Binding.lean)：束縛下での自由変数と束縛変数の扱い
- [Checks/Composition](Checks/Composition.lean)：依存する API の合成順、重複の除去と混合導出
