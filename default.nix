{ pkgs ? import <nixpkgs> {} }:

pkgs.stdenv.mkDerivation
{
  name = "Typonomikon";

  src = with pkgs.lib.fileset; toSource
  {
    root = ./.;

    fileset = unions
    [
      ./_CoqProject
      ./build.sh
      (fileFilter (f: f.hasExt "v") ./book)
      (fileFilter (f: f.hasExt "v") ./code)
      ./assets
      (fileFilter (f: f.hasExt "dot") ./txt)
    ];
  };

  nativeBuildInputs = with pkgs;
  [
    coqPackages_8_20.coq
    graphviz
    (texliveSmall.withPackages (pkgs: with pkgs;
    [
        latexmk
        babel-polish
        babel-greek
        lh
        cm-super
        pdfpages
        preprint
        polski
        textgreek
        greek-fontenc
        greek-inputenc
        cbfonts
        underscore
        geometry
    ]))
  ];

  # Make graphviz work.
  FONTCONFIG_FILE = pkgs.makeFontsConf
  {
    fontDirectories = [ pkgs.dejavu_fonts ];
  };

  buildPhase =
  ''
    export XDG_CACHE_HOME="$TMPDIR"
    patchShebangs build.sh
    ./build.sh
  '';

  installPhase =
  ''
    mkdir -p $out
    cp -r docs tex/Książka.pdf "$out/"
  '';
}
