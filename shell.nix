{ pkgs ? import <nixpkgs> {} }:

pkgs.mkShell
{
  inputsFrom =
  [
    (import ./default.nix { inherit pkgs; })
  ];

  packages = with pkgs;
  [
    coqPackages_8_20.coqide
  ];

  shellHook =
  ''
    GREEN="\033[1;32m"
    RESET="\033[0m"

    export PROJECT_ROOT=$(pwd)
    export PS1="\n\[''${GREEN}\]Typonomikon\''${PWD#\''$PROJECT_ROOT}>\[''${RESET}\] "

    echo ""
    echo -e "Typonomikon"
    echo ""
    echo -e "''${GREEN}./build.sh''${RESET} — Zbuduj wszystko"
    echo -e "''${GREEN}coqide''${RESET}     — CoqIDE"
  '';
}
