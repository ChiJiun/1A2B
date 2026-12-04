# 文獻紀錄：AB(5,c) 的既有結果

查核日期：2026-12-04（含 2025–2026 年的新文獻）。引用格式見同目錄的 `references.bib`。

在這次查到的範圍內，沒有任何公開文獻給出 `ab(5,c)`（`c ≥ 6`）的精確值，也沒有任何 `p = 5` 的下界證明。已公開的只有兩件事：`ab(5,5) = 6`（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)），以及五位數、十個數字的 7 手上界（一則 2013 年的貼文宣稱，2026 年有一份公開且可驗證的策略樹）。因此本專案的 `ab(5,6)`、`ab(5,7)`、`ab(5,8)`、`ab(5,9)` 四個值與 `ab(5,10) ≥ 7` 這個下界，目前都沒有找到先例。

## 宣稱與先例對照

| 本專案的宣稱 | 查到的既有公開結果 | 判定 |
|---|---|---|
| ab(5,5) = 6 | Jäger & Peczarski 2015 的對角線表列出 ab(5,5) = 6 | 已知，本專案重現 |
| ab(5,6) = 6、ab(5,7) = 6 | 未找到任何上界或下界 | 未見先例 |
| ab(5,8) = 7、ab(5,9) = 7 | 未找到任何上界或下界 | 未見先例 |
| ab(5,10) ≤ 7 | Hürter 2013 宣稱可在 7 手內解完，未附策略；Weijie608 2026 公開了完整策略樹 | 已知，不可宣稱優先 |
| ab(5,10) ≥ 7 | 未找到；Weijie608 2026 明言沒有證明 7 是最小值 | 未見先例 |
| 7 ≤ ab(5,11) ≤ 8 | 未找到 | 未見先例 |
| ab(p,c)，p ≤ 4、c ≤ 10 | Jäger & Peczarski 2015 的表與公式 | 已知，本專案作為回歸測試重現 |
| capacity 飽和：c ≥ kp 時 M(k;p,c) = M(k;p,kp) | 未找到相同的敘述 | 寫論文前需再查一次 |

「未見先例」的意思是這次搜尋沒有找到，不是證明不存在；搜尋範圍見文末。

## 既有的精確值

### Jäger 與 Peczarski 的結果

這是與本專案最直接相關的論文，定義也相同：secret 與每一手都是相異顏色，遊戲在得到 p 個黑釘時結束，最後那一手計入手數（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)；預印本 [arXiv:1306.1713](https://doi.org/10.48550/arXiv.1306.1713)）。論文對 p = 2、3 給出封閉公式：`ab(2,c) = ⌈c/2⌉ + 1`；`ab(3,c) = ⌊c/3⌋ + 3`（3 ≤ c ≤ 7）與 `⌊(c+1)/3⌋ + 3`（c ≥ 8）。對 p = 4，它給出 `ab(4,c) = ⌊(c+2)/3⌋ + 3`（4 ≤ c ≤ 11）與 `ab(4,12) = ab(4,13) = 8`，c ≥ 14 時上下界相差 1。

對 p ≥ 5，論文只有對角線的值：`ab(5,5) = 6` 與 `ab(6,6) = 7`。全文沒有任何 `ab(5,c)`（c > 5）的值或界，並把「五個 peg 的情形」列為未來工作。作者指出他們的方法原則上適用於任何固定的 peg 數，但終局需要大約 p² 個顏色，secret 數量成長太快。

論文的下界工具與本專案不同，值得在論文中對照。它引入兩個輔助遊戲：`ab_*`（提問可以用一個不會出現在 secret 裡的額外顏色）與 `ab^*`（前幾手固定）。由此得到 `ab(p,c) ≥ ⌊(c−c₀)/p⌋ + ab_*(p,c₀)` 這類不等式，把大的 c 化約到小的 c。本專案用的是 stabilizer 軌道加上 exact capacity 的反證 certificate。若日後要處理 p = 5 的大 c，這條不等式是現成的路，但需要先算出 `ab_*(5,c₀)`。

### 四位數與更小的情形

四位數、十個數字的最壞情況是 7 手，這是多個來源一致的結果。期刊論文以 k-way-branching 找上界、以 pigeonhole 剪枝的 backtracking 證下界（[Chen et al. 2007](https://doi.org/10.1016/j.ejor.2006.08.058) (not read in full)）；Hürter 2013 的貼文也獨立陳述 6 手不可能；Slovesnov 的網頁進一步指出最佳策略恰有 50 個 secret 需要 7 手（Slovesnov，網頁，只讀到搜尋片段）。平均手數的最佳值是 26274/5040 ≈ 5.213，由完全搜尋得到（[Tanaka 1996](https://doi.org/10.48550/arXiv.2207.04845)）。

p = 2 與 p = 3 的公式最早來自臺灣師範大學的一系列工作：2×n 的圖分割方法（Chen & Lin 2004，JISE (not read in full)）與 3×n 的 structural reduction（[Huang & Lin 2010](https://doi.org/10.1007/978-3-642-12993-3_16) (not read in full)），後者也收在 Huang 2009 的博士論文裡（只讀到摘要）。日本方面另有 3×N 最佳策略的獨立工作（Shinoda 2012 (not read in full)）。Jäger 與 Peczarski 認為 3×n 的原始證明不完整，並以計算確認了 c ≤ 13 的值。

## 五位數的既有工作

五位數的公開結果全部是上界或平均值，沒有下界。最早的是 2013 年新聞群組的一則貼文：作者列出多個 Mastermind 變體的結果，其中一句說五個 peg、十個數字、30,240 種可能的 Bulls and Cows 可以在 7 手內解完，沒有附策略、方法或下界（Hürter 2013，貼文）。同一則貼文對四位數明確說 6 手不可能，對五位數則沒有這樣的陳述。

2026 年有一份公開的完整策略：對全部 30,240 個 secret 都在 7 手內猜中，平均 171689/30240 ≈ 5.6775 手，附獨立的重播驗證程式（Weijie608 2026，GitHub）。它的說明文件明言這只是構造性的上界，不證明 7 是最小值；它也引用了 Hürter 2013，並因此不宣稱對「7」這個數字的優先權。本專案的 (5,10) 上界同樣不應宣稱優先；新的部分是下界。

另有兩份工作碰到五位數但不涉及最壞情況的精確值。一篇會議論文以篩選、候選排序與機器學習等非決定性方法，報告五位數平均 5.7800 手、六位數平均 6.3999 手，摘要沒有最壞情況的數字（[Liu & Chen 2012](https://ah.lib.nccu.edu.tw/item?item_id=110905) (not read in full)；機構典藏紀錄所列的 DOI 無法解析，IEEE Xplore 也查不到這篇）。一篇 2022 年的網路文章以完全搜尋求出 3 位數十個數字為 7 手、4 位數六個數字為 5 手等小尺寸的結果，並說明最大的幾個尺寸因計算時間過長而略去；文中沒有五位數的值，它的完整結果表是圖片，這次沒有讀到（yasagureprog 2022，Qiita）。

## 2026 年的新工作

2026 年下半這個題目明顯變熱，但新出現的工作都沒有碰到五位數最壞情況的下界。除了上一節的策略樹（10 月），11 月 26 日有一份預印本在「每一手都必須是仍然可能的 secret」的限制下，求平均手數最少的決策樹：四位數的最佳總手數是 26,688（5,040 個 secret，允許首位為 0），並給出長度到四的精確平均值與長度到十的界（[Kim 2026](https://doi.org/10.5281/zenodo.24541919) (not read in full)）。它處理的是平均值，而且限制了可猜的集合，與本專案的最壞情況、任意猜測是不同的問題。不過它是第二階段（average-case）必須先讀的文獻，長度五的平均值的界很可能已經在裡面。

同一天另一份預印本處理允許重複顏色的 Mastermind 的「只記得上一手」版本，確定了數個黑釘 Mastermind 的值，並附上策略表、檢查程式、Lean 檔與 certificate，也聲明了 AI 工具的使用方式（[Jung 2026](https://doi.org/10.5281/zenodo.24558403) (not read in full)）。題目與本專案不同，但它的發表形式正是本專案可以參照的先例：certificate、可重跑的檢查器、Lean，以及 AI 使用聲明。

其餘 2026 年的工作不涉及最佳手數。兩篇 arXiv 預印本把 Bulls and Cows 當作語言模型的測試（[Kocakir & Ugurdag 2026](https://doi.org/10.48550/arXiv.2611.36717) (not read in full)；[Khizbullin & Pugh 2026](https://doi.org/10.48550/arXiv.2612.01210) (not read in full)）。前者用的是首位不為 0 的五位數，全文沒有關於最少手數的陳述，理論部分只引用 Knuth 對 Mastermind 的結果；後者是單字版本。只有黑釘回應的排列版 Mastermind 另有關於相鄰猜測限制的結果（[Subercaseaux 2026](https://doi.org/10.48550/arXiv.2601.19161) (not read in full)）。

三份直接相關的公開成果集中出現在 2026 年 10 月到 11 月，所以「未見先例」有時效，投稿或公開預印本前需要重查一次。

## 相鄰但不同的問題

以下工作常與本題一起被引用，但問題不同，結果不能直接搬用。

只有黑釘回應的變體有自己的結果：`abb(2,c) = c`、`abb(3,c) = c + 1`，以及 p = 4 的界（[Jäger & Peczarski 2015](https://doi.org/10.1016/j.dam.2014.10.032)）；排列情形（c = p）的查詢複雜度另有專門的分析（[El Ouali et al. 2018](https://doi.org/10.3390/g9010002) (not read in full)）。靜態版本要求一次問完所有問題，有 p = 2、3 的最佳策略與一般的界（[Glazik et al. 2017](https://doi.org/10.1007/978-3-319-71147-8_28) (not read in full)；[Glazik et al. 2021](https://doi.org/10.1016/j.disc.2020.112253) (not read in full)；[Jäger & Drewes 2023](https://doi.org/10.1142/S1793830923500490) (not read in full)）。記憶體受限的 Mastermind 變體另有專文（[Jäger & Peczarski 2015b](https://doi.org/10.1016/j.tcs.2015.06.039) (not read in full)）。

期望值方面，p = 2 的公式有自動化的證明（[Peczarski 2018](https://doi.org/10.48550/arXiv.1808.03849) (not read in full)），四位數的最佳平均值見上一節；2026 年的新結果見上一節。Mastermind 各變體的查詢複雜度另有漸近分析（[Berger et al. 2018](https://doi.org/10.1016/j.disc.2017.11.004) (not read in full)；[Martinsson & Su 2023](https://doi.org/10.1017/S0963548323000366) (not read in full)）。允許重複顏色的 Mastermind 則是另一個碼空間（[Jäger & Peczarski 2009](https://doi.org/10.1016/j.ipl.2009.02.016) (not read in full)；[Ville 2013](https://doi.org/10.48550/arXiv.1305.1010)）。

## 搜尋範圍

| 來源 | 做了什麼 | 結果 |
|---|---|---|
| OpenAlex | Jäger & Peczarski 2015 的全部引用文獻 | 12 篇，沒有一篇處理可調適、含白釘、p = 5 的精確值 |
| OpenAlex | 關鍵字：AB game、Bulls and Cows、AB-Mastermind、permutation Mastermind | 相關者已列入本檔，其餘是同名的無關主題 |
| arXiv | 六組查詢（bulls and cows、AB game、permutation mastermind、black-peg 等） | 8 篇，沒有 p = 5 的精確值 |
| arXiv，2025–2026 | mastermind、bulls and cows、AB game，依投稿日期排序 | 相關的 3 篇都已列入，沒有最佳手數的新結果 |
| OpenAlex，2025 之後 | Bulls and Cows、AB game、Mastermind 加 pegs／codebreaker／worst case 等 | 32 筆，相關的是 Kim 2026 與 Jung 2026 |
| SciSpace | 以自然語言問五位數的最壞情況與下界 | 沒有新的相關論文 |
| 網頁搜尋 | 英文、繁體與簡體中文、日文、俄文的查詢 | 找到 Hürter 2013、Weijie608 2026、Liu & Chen 2012、Qiita 2022 |
| 網頁搜尋（中文） | 臺灣師範大學林順喜指導的 AB game 學位論文 | 找到 Huang 2009 的博士論文：4×10 的平均值與 3×n 的最壞情況，摘要沒有 5×n |

Coverage: 除了 Weijie608 的說明文件是直接讀原文，其餘標示為已讀的論文與網頁，是透過擷取工具對全文所做的自動摘要讀到的，引用其中的確切數字前請對照原文；標了 (not read in full) 的只讀到摘要或書目紀錄。Google Scholar 與 Semantic Scholar 的引用清單這次查不到；Chen et al. 2007 的全文被出版社的機器人檢查擋住，它的研討會版本（Chen & Lin 2004，ICS）只確認了書目，Francis 的《Strategies for playing MOO》打不開，Qiita 文章的結果表是圖片；Kim 2026 的 PDF 因為 Zenodo 限流沒有讀到，兩篇 2026 年的 arXiv 預印本只對全文做了關鍵字檢視。所以「未見先例」只代表這些搜尋沒有找到。
