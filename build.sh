#!/usr/bin/env bash

# Wywal się przy pierwszym błędzie.
set -euo pipefail

# Skrypt powinien działać niezaleźnie od folderu, z którego go uruchomiono.
cd "$(dirname "$0")"

# Zrób nowego makefile'a na wypadek, gdyby pojawiły się jakieś nowe pliki .v
shopt -s globstar
coq_makefile -f _CoqProject -o makefile ./**/*.v

# Skompiluj pliki .v
make -j "${NIX_BUILD_CORES:-$(nproc)}"

# Komenda budująca wspólna dla wersji HTML i PDF.
# Opcje:
# --files-from <(tac assets/chapters.txt)   — weź źródła z listy rozdziałów, w odwrotnej kolejności (bo coqdoc znowu odwraca...)
# --no-lib-name --lib-subtitles             — ładniejszy format tytułu rozdziału
# --parse-comments                          — wyświetlaj normalnie komentarze postaci (* ===> cośtam *)
# --no-index                                — wywal indeks (czyli spis identyfikatorów, definicji, twierdzeń, etc.)
# --toc --toc-depth 3                       — spis treści o głębokości 3
# "$@"                                      — przekaż resztę argumentów, zachowując ich oryginalny podział
build_coqdoc()
{
  coqdoc                                    \
    --files-from <(tac assets/chapters.txt) \
    --no-lib-name --lib-subtitles           \
    --parse-comments                        \
    --no-index                              \
    --toc --toc-depth 3                     \
    "$@"
}

# Zbuduj wersję HTML.

# Skasuj stare wyjście .html i utwórz folder od nowa.
rm -rf docs/
mkdir docs/

# Wygeneruj wersję HTML.
# Opcje:
# -d docs                          — umieść pliki wyjściowe w docs/
# --html                           — wyjście w formacie HTML
# --with-footer assets/footer.html — dodaj stopkę (która jest pusta)
# --with-header assets/header.html — dodaj nagłówek (niepusty)
build_coqdoc                       \
  -d docs                          \
  --html                           \
  --with-header assets/header.html \
  --with-footer assets/footer.html

# Dodaj okładkę, style .css i pliki .js (potrzebne nie pamiętam do czego).
cp assets/*.css assets/*.js assets/*.jpg assets/index.html docs/

# Zbuduj wersję PDF.

# Utwórz folder na output .tex i .pdf, jeśli go nie ma.
mkdir -p tex/

# Wygeneruj wersję TeX.
# Opcje:
# -o tex/Typonomikon.tex           — umieść pliki wyjściowe w tex/
# --latex                          — wyjście w formacie TeX
# -p "\input{assets/preamble.tex}" — dodaj preambułę z okładką i różnymi poprawkami
build_coqdoc                       \
  -o tex/Typonomikon.tex           \
  --latex                          \
  -p "\input{assets/preamble.tex}"

# Wyświetlaj normalny kod w ASCII, a nie symbole.
sed -i -E -f assets/coqdoc-tex-ascii.sed tex/Typonomikon.tex

# Napraw linki zawierające # w wygenerowanym pliku .tex
sed -i -E 's/(\\url\{[^}#]*)#/\1\\#/g' tex/Typonomikon.tex

# Skompiluj źródła .tex do PDF i umieść w tex/.
latexmk tex/Typonomikon.tex -outdir=tex/ -pdf -quiet

# Zbuduj obrazki, których źródła się zmieniły.
# Obrazki nie występują w książce.
for src in txt/**/*.dot; do
  dst="${src%.dot}.jpg"
  if [[ "$src" -nt "$dst" ]]
  then
    dot "$src" -Tjpg -o "$dst"
  fi
done
